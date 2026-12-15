import P.RationalAdjointSpan_M74189

noncomputable section
namespace w_arith.EffectiveForm_1.AbsoluteValueIntegrality
open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable

section
variable {k : Type} [Field k]

theorem val_nil (x : ℕ → k) : Sea_100.val x [] = 0 := by
  simp only [Sea_100.val, List.map_nil, List.sum_nil]

theorem val_cons_1 (x : ℕ → k) (m : Bool × List ℕ) (q : Sea_100) :
    Sea_100.val x (m :: q) = (if m.1 then -1 else 1) * (m.2.map x).prod + Sea_100.val x q := by
  simp only [Sea_100.val, List.map_cons, List.sum_cons]

theorem prod_mem_coordinate_valuation (S : Subring k) (x : ℕ → k) (hx : ∀ i, x i ∈ S) (l : List ℕ) : (l.map x).prod ∈ S := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil]; exact S.one_mem
  | cons a l ih => rw [List.map_cons, List.prod_cons]; exact S.mul_mem (hx a) ih

theorem aeval_aeval_mem_subring (S : Subring k) (x : ℕ → k) (hx : ∀ i, x i ∈ S) (q : Sea_100) : Sea_100.val x q ∈ S := by
  induction q with
  | nil => rw [val_nil]; exact S.zero_mem
  | cons m q ih =>
    rw [val_cons_1]
    refine S.add_mem (S.mul_mem ?_ (prod_mem_coordinate_valuation S x hx _)) ih
    split_ifs
    · exact S.neg_mem S.one_mem
    · exact S.one_mem

theorem val_map_ring_hom {k' : Type} [Field k'] (σ : k →+* k') (x : ℕ → k) (q : Sea_100) :
    Sea_100.val (σ ∘ x) q = σ (Sea_100.val x q) := by
  induction q with
  | nil => rw [val_nil, val_nil, map_zero]
  | cons m q ih =>
    rw [val_cons_1, val_cons_1, ih, map_add, map_mul, map_list_prod, List.map_map]
    split_ifs <;> simp

theorem map_inverse_spectral_bound {k' : Type} [Field k'] (σ : k →+* k') (y : k) (z : ℕ → k) :
    bound_of_adjoint_spectral_condition (σ y)⁻¹ (σ ∘ z) = σ ∘ bound_of_adjoint_spectral_condition y⁻¹ z := by
  funext i
  cases i with
  | zero => exact (map_inv₀ σ y).symm
  | succ n => rfl

theorem valuation_operator_bounds_map_iff {k' : Type} [Field k'] (σ : k →+* k') {N : ℕ} {y : k} {z : ℕ → k} :
    ValuationOperatorBounds N (σ y) (σ ∘ z) ↔ ValuationOperatorBounds N y z := by
  unfold ValuationOperatorBounds
  rw [map_inverse_spectral_bound]
  constructor
  · rintro ⟨M, hM, q, hq, h⟩
    refine ⟨M, hM, q, hq, σ.injective ?_⟩
    rw [val_map_ring_hom] at h
    rw [map_mul, map_natCast]
    exact h
  · rintro ⟨M, hM, q, hq, h⟩
    refine ⟨M, hM, q, hq, ?_⟩
    rw [val_map_ring_hom, ← h, map_mul, map_natCast]

theorem absolute_value_of_natural_bounded (v : AbsoluteValue k ℝ) (n : ℕ) : v n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc v (n + 1) ≤ v n + v 1 := v.add_le _ _
      _ = v n + 1 := by rw [v.map_one]
      _ ≤ n + 1 := by linarith

theorem nat_cast_le_one_of_nonarchimedean (v : AbsoluteValue k ℝ) (wed_100 : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (wed_100 _ _).trans (max_le ih (le_of_eq v.map_one))

theorem absolute_value_list_prod_le_one (v : AbsoluteValue k ℝ) (l : List k) (h : ∀ a ∈ l, v a ≤ 1) : v l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, v.map_mul]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    calc v a * v l.prod ≤ 1 * 1 := mul_le_mul h1 h2 (v.nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem signed_monomial_abs_le_one (v : AbsoluteValue k ℝ) (x : ℕ → k) (hx : ∀ i, v (x i) ≤ 1) (m : Bool × List ℕ) :
    v ((if m.1 then -1 else 1) * (m.2.map x).prod) ≤ 1 := by
  have hs : v (if m.1 then -1 else 1) = 1 := by split_ifs <;> simp
  rw [v.map_mul, hs, one_mul]
  exact absolute_value_list_prod_le_one v _ fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact hx i

theorem search_value_le_length (v : AbsoluteValue k ℝ) (x : ℕ → k) (hx : ∀ i, v (x i) ≤ 1) (q : Sea_100) :
    v (Sea_100.val x q) ≤ q.length := by
  induction q with
  | nil => simp [val_nil]
  | cons m q ih =>
    rw [val_cons_1, List.length_cons, Nat.cast_succ]
    have h1 := signed_monomial_abs_le_one v x hx m
    have h2 := v.add_le ((if m.1 then -1 else 1) * (m.2.map x).prod) (Sea_100.val x q)
    linarith

theorem nonarchimedean_search_value_le_one (v : AbsoluteValue k ℝ) (wed_100 : IsNonarchimedean v) (x : ℕ → k)
    (hx : ∀ i, v (x i) ≤ 1) (q : Sea_100) : v (Sea_100.val x q) ≤ 1 := by
  induction q with
  | nil => simp [val_nil]
  | cons m q ih =>
    rw [val_cons_1]
    exact (wed_100 _ _).trans (max_le (signed_monomial_abs_le_one v x hx m) ih)

theorem length_le_encode_1 (q : Sea_100) : q.length ≤ encode q := by
  induction q with
  | nil => simp
  | cons m q ih =>
    rw [Encodable.encode_list_cons, List.length_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair _ _))

theorem factorial_mul_absolute_value_bounds {N : ℕ} {y : k} {z : ℕ → k} (v : AbsoluteValue k ℝ) (hc : ValuationOperatorBounds N y z) (hz : ∀ u, v (z u) ≤ 1) :
    v (N + 1).factorial * v y ≤ (N + 2).factorial ∧
      (IsNonarchimedean v → v (N + 1).factorial * v y ≤ 1) := by
  obtain ⟨M, hM, q, hq, h⟩ := hc
  obtain ⟨K, hK⟩ : (M + 1) ∣ (N + 1).factorial := Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ hM)
  have hfac : v ((N + 1).factorial : k) = v (K : k) * v ((M + 1 : ℕ) : k) := by
    rw [hK, Nat.cast_mul, v.map_mul, mul_comm]
  have h_le_1590 : (K : ℝ) ≤ (N + 1).factorial := by
    have : K ≤ (N + 1).factorial := by rw [hK]; exact Nat.le_mul_of_pos_left K (Nat.succ_pos M)
    exact_mod_cast this
  have hF : ((N + 1).factorial : ℝ) * (N + 2) = (N + 2).factorial := by
    rw [Nat.factorial_succ (N + 1)]; push_cast; ring
  rcases le_or_gt (v y) 1 with hy | hy
  · have h0 := v.nonneg y
    have hf := absolute_value_of_natural_bounded v (N + 1).factorial
    have hle : ((N + 1).factorial : ℝ) ≤ (N + 2).factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    refine ⟨?_, fun wed_100 => ?_⟩
    · calc v ((N + 1).factorial : k) * v y ≤ ((N + 1).factorial : ℝ) * 1 :=
            mul_le_mul hf hy h0 (by positivity)
        _ ≤ (N + 2).factorial := by rw [mul_one]; exact hle
    · calc v ((N + 1).factorial : k) * v y ≤ 1 * 1 :=
            mul_le_mul (nat_cast_le_one_of_nonarchimedean v wed_100 _) hy h0 zero_le_one
        _ = 1 := one_mul 1
  · have hx : ∀ i, v (bound_of_adjoint_spectral_condition y⁻¹ z i) ≤ 1 := by
      intro i
      cases i with
      | zero =>
        show v y⁻¹ ≤ 1
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ hy.le
      | succ n => exact hz n
    have h_loc_3471 : v ((M + 1 : ℕ) : k) * v y = v (Sea_100.val (bound_of_adjoint_spectral_condition y⁻¹ z) q) := by rw [← v.map_mul, h]
    refine ⟨?_, fun wed_100 => ?_⟩
    · have h1 : v (Sea_100.val (bound_of_adjoint_spectral_condition y⁻¹ z) q) ≤ N :=
        (search_value_le_length v _ hx q).trans (by exact_mod_cast (length_le_encode_1 q).trans hq)
      rw [hfac, mul_assoc, h_loc_3471]
      calc v (K : k) * v (Sea_100.val (bound_of_adjoint_spectral_condition y⁻¹ z) q) ≤ (K : ℝ) * N :=
            mul_le_mul (absolute_value_of_natural_bounded v K) h1 (v.nonneg _) (Nat.cast_nonneg _)
        _ ≤ (N + 1).factorial * (N + 2) :=
            mul_le_mul h_le_1590 (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (N + 2).factorial := hF
    · rw [hfac, mul_assoc, h_loc_3471]
      calc v (K : k) * v (Sea_100.val (bound_of_adjoint_spectral_condition y⁻¹ z) q) ≤ 1 * 1 :=
            mul_le_mul (nat_cast_le_one_of_nonarchimedean v wed_100 K) (nonarchimedean_search_value_le_one v wed_100 _ hx q) (v.nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem integral_of_mem_adjoin_inv_1 {A : Type} [CommRing A] [Algebra A k] {y : k} (hy : y ≠ 0)
    (h : y ∈ Algebra.adjoin A {y⁻¹}) : IsIntegral A y := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨g, hg⟩ := (AlgHom.mem_range _).1 h
  have exists_root_action_scalar : ∀ i ∈ Finset.range (g.natDegree + 1), y ^ g.natDegree * (g.coeff i • y⁻¹ ^ i) =
      algebraMap A k (g.coeff i) * y ^ (g.natDegree - i) := by
    intro i hi
    have combine_arithmetic_bounds : i ≤ g.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Algebra.smul_def, ← pow_sub_mul_pow y combine_arithmetic_bounds, inv_pow]
    calc y ^ (g.natDegree - i) * y ^ i * (algebraMap A k (g.coeff i) * (y ^ i)⁻¹)
        = algebraMap A k (g.coeff i) * y ^ (g.natDegree - i) * (y ^ i * (y ^ i)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hy), mul_one]
  have key : y ^ (g.natDegree + 1) =
      ∑ i ∈ Finset.range (g.natDegree + 1), algebraMap A k (g.coeff i) * y ^ (g.natDegree - i) := by
    have e := Polynomial.aeval_eq_sum_range (p := g) y⁻¹
    rw [hg] at e
    calc y ^ (g.natDegree + 1) = y ^ g.natDegree * ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i • y⁻¹ ^ i := by
          rw [← e, pow_succ]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        exact exists_root_action_scalar i hi
  refine ⟨Polynomial.X ^ (g.natDegree + 1) - ∑ i ∈ Finset.range (g.natDegree + 1),
    Polynomial.C (g.coeff i) * Polynomial.X ^ (g.natDegree - i), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    have hle : (∑ i ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (g.coeff i) * Polynomial.X ^ (g.natDegree - i)).natDegree ≤ g.natDegree :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    exact (Polynomial.degree_le_of_natDegree_le hle).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [key, sub_self]

end

section
variable {k : Type} [Field k] [CharZero k]

theorem mem_augmented_adjoin_of_integral {z : ℕ → k} {y : k} (hy : y ≠ 0)
    (h : IsIntegral (Algebra.adjoin ℚ (Set.range z)) y) :
    y ∈ Algebra.adjoin ℚ (Set.range (bound_of_adjoint_spectral_condition y⁻¹ z)) := by
  obtain ⟨p, hp, he⟩ := h
  have hsub : ∀ a : Algebra.adjoin ℚ (Set.range z), (a : k) ∈ Algebra.adjoin ℚ (Set.range (bound_of_adjoint_spectral_condition y⁻¹ z)) :=
    fun a => Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i + 1, rfl⟩) a.2
  have hu : y⁻¹ ∈ Algebra.adjoin ℚ (Set.range (bound_of_adjoint_spectral_condition y⁻¹ z)) := Algebra.subset_adjoin ⟨0, rfl⟩
  have hd : p.natDegree ≠ 0 := by
    intro h0
    rw [hp.natDegree_eq_zero] at h0
    rw [h0, Polynomial.eval₂_one] at he
    exact one_ne_zero he
  obtain ⟨e, lie_bracket_eq_zero_of_ne⟩ : ∃ e, p.natDegree = e + 1 := Nat.exists_eq_succ_of_ne_zero hd
  rw [hp.as_sum] at he
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at he
  rw [lie_bracket_eq_zero_of_ne] at he
  have e1 : y ^ (e + 1) = -∑ i ∈ Finset.range (e + 1),
      algebraMap (Algebra.adjoin ℚ (Set.range z)) k (p.coeff i) * y ^ i := eq_neg_of_add_eq_zero_left he
  have e2 : y = y ^ (e + 1) * y⁻¹ ^ e := by
    rw [pow_succ', inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy), mul_one]
  have hy' : y = -∑ i ∈ Finset.range (e + 1),
      algebraMap (Algebra.adjoin ℚ (Set.range z)) k (p.coeff i) * y⁻¹ ^ (e - i) := by
    conv_lhs => rw [e2, e1, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [← pow_sub_mul_pow y⁻¹ hi']
    calc algebraMap (Algebra.adjoin ℚ (Set.range z)) k (p.coeff i) * y ^ i * (y⁻¹ ^ (e - i) * y⁻¹ ^ i)
        = algebraMap (Algebra.adjoin ℚ (Set.range z)) k (p.coeff i) * y⁻¹ ^ (e - i) * (y * y⁻¹) ^ i := by
          rw [mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ hy, one_pow, mul_one]
  have hm : -∑ i ∈ Finset.range (e + 1), algebraMap (Algebra.adjoin ℚ (Set.range z)) k (p.coeff i) * y⁻¹ ^ (e - i) ∈
      Algebra.adjoin ℚ (Set.range (bound_of_adjoint_spectral_condition y⁻¹ z)) := Subalgebra.neg_mem _ (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hsub (p.coeff i))
    (Subalgebra.pow_mem _ hu (e - i)))
  rwa [← hy'] at hm

theorem exists_nat_mul_mem_int_adjoin {s : Set k} {w : k} (h : w ∈ Algebra.adjoin ℚ s) :
    ∃ D : ℕ, 0 < D ∧ (D : k) * w ∈ Algebra.adjoin ℤ s := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, by rw [Nat.cast_one, one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap r =>
    refine ⟨r.den, r.den_pos, ?_⟩
    have hd : (r.den : k) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
    have : (r.den : k) * algebraMap ℚ k r = (r.num : k) := by
      rw [eq_ratCast (algebraMap ℚ k) r, Rat.cast_def]
      field_simp
    rw [this]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨D, hD, hx⟩ := hx
    obtain ⟨E, hE, hy⟩ := hy
    refine ⟨D * E, Nat.mul_pos hD hE, ?_⟩
    have : ((D * E : ℕ) : k) * (x + y) = (E : k) * ((D : k) * x) + (D : k) * ((E : k) * y) := by
      push_cast; ring
    rw [this]
    exact add_mem (mul_mem (natCast_mem _ E) hx) (mul_mem (natCast_mem _ D) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨D, hD, hx⟩ := hx
    obtain ⟨E, hE, hy⟩ := hy
    refine ⟨D * E, Nat.mul_pos hD hE, ?_⟩
    have : ((D * E : ℕ) : k) * (x * y) = ((D : k) * x) * ((E : k) * y) := by push_cast; ring
    rw [this]
    exact mul_mem hx hy

theorem integral_iff_exists_valuation_operator_bounds (hc : bombieri_lang_height_bound_2) (y : k) (z : ℕ → k) :
    IsIntegral (Algebra.adjoin ℚ (Set.range z)) y ↔ ∃ N, ValuationOperatorBounds N y z := by
  constructor
  · intro hint
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, 0, le_rfl, [], by simp, by simp [val_nil]⟩
    obtain ⟨D, hD, hm⟩ := exists_nat_mul_mem_int_adjoin (mem_augmented_adjoin_of_integral hy hint)
    rw [Algebra.adjoin_range_eq_range_aeval] at hm
    obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 hm
    obtain ⟨-, -, -, -, -, -, hs⟩ := hc [] []
    obtain ⟨r, hr, -⟩ := hs f
    obtain ⟨-, -, -, -, -, com_102, -⟩ := hc r []
    refine ⟨max (D - 1) (encode r), D - 1, le_max_left _ _, r, le_max_right _ _, ?_⟩
    rw [com_102, hr, hf, Nat.sub_add_cancel hD]
  · rintro ⟨N, M, hM, q, hq, h⟩
    rcases eq_or_ne y 0 with rfl | hy
    · exact isIntegral_zero
    apply integral_of_mem_adjoin_inv_1 hy
    have hx : ∀ i, bound_of_adjoint_spectral_condition y⁻¹ z i ∈ (Algebra.adjoin (Algebra.adjoin ℚ (Set.range z)) {y⁻¹}).toSubring := by
      intro i
      cases i with
      | zero => exact Algebra.subset_adjoin rfl
      | succ n =>
        have hz : z n ∈ Algebra.adjoin ℚ (Set.range z) := Algebra.subset_adjoin ⟨n, rfl⟩
        exact (Algebra.adjoin (Algebra.adjoin ℚ (Set.range z)) {y⁻¹}).algebraMap_mem
          (⟨z n, hz⟩ : Algebra.adjoin ℚ (Set.range z))
    have wed_100 := aeval_aeval_mem_subring _ _ hx q
    rw [← h] at wed_100
    have hinv : ((M + 1 : ℕ) : k)⁻¹ ∈ Algebra.adjoin ℚ (Set.range z) := by
      have := (Algebra.adjoin ℚ (Set.range z)).algebraMap_mem (((M + 1 : ℕ) : ℚ)⁻¹)
      rwa [map_inv₀, map_natCast] at this
    have first_period_eq : ((M + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)
    have e : y = algebraMap (Algebra.adjoin ℚ (Set.range z)) k ⟨_, hinv⟩ * (((M + 1 : ℕ) : k) * y) := by
      show y = ((M + 1 : ℕ) : k)⁻¹ * (((M + 1 : ℕ) : k) * y)
      rw [← mul_assoc, inv_mul_cancel₀ first_period_eq, one_mul]
    have hm := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem
      (Algebra.adjoin (Algebra.adjoin ℚ (Set.range z)) {y⁻¹}) (⟨_, hinv⟩ : Algebra.adjoin ℚ (Set.range z))) wed_100
    rwa [← e] at hm

end

end AbsoluteValueIntegrality

open AbsoluteValueIntegrality in
theorem integral_abs_intermediate_field : absolute_value_family_condition := fun growth_duality_hypotheses_of_size_bounds _ =>
  { mono := fun {_} _ {N N'} {y z} hN h => by
      unfold ValuationOperatorBounds at *
      obtain ⟨M, hM, q, hq, h⟩ := h
      exact ⟨M, hM.trans hN, q, hq.trans hN, h⟩
    map := fun σ => valuation_operator_bounds_map_iff σ
    ex := fun y z => integral_iff_exists_valuation_operator_bounds growth_duality_hypotheses_of_size_bounds.code y z
    le := fun v hc hz => factorial_mul_absolute_value_bounds v hc hz }

end w_arith.EffectiveForm_1
