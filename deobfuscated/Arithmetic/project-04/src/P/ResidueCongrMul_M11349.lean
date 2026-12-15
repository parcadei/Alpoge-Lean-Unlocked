import P.ModelLiftingPrinciples_M96061

open w_arith.V

namespace w_arith.dyadic_derivation_condition

namespace ValuedAbsoluteValues

variable {K : Type} [Field K]

theorem val_eq_hom_of_mem {F : Type} [Field F] (z : FieldValuedPoint K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [FieldValuedPoint.val, hx]

theorem has_value_at_add {F : Type} [Field F] (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (add_mem hx hy), ← map_add]
  rfl

theorem residue_congr_mul {F : Type} [Field F] (z : FieldValuedPoint K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (mul_mem hx hy), ← map_mul]
  rfl

theorem val_int_cast {F : Type} [Field F] (z : FieldValuedPoint K F) (n : ℤ) : z.val (n : K) = n := by
  rw [val_eq_hom_of_mem z (intCast_mem z.A n), ← map_intCast z.φ n]
  congr 1

theorem val_nat_cast {F : Type} [Field F] (z : FieldValuedPoint K F) (n : ℕ) : z.val (n : K) = n := by
  simpa using val_int_cast z n

theorem place_val_linear_combination {F B : Type} [Field F] (z : FieldValuedPoint K F) (s : Finset B) (u : B → K) (hu : ∀ β, u β ∈ z.A) :
    z.val (∑ β ∈ s, u β) = ∑ β ∈ s, z.val (u β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_int_cast z 0
  | insert β s hβ ih =>
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, has_value_at_add z (hu β) (sum_mem fun γ _ => hu γ), ih]

theorem abs_int_cast_le {F : Type} [Field F] (w : AbsoluteValue F ℝ) (n : ℤ) : w n ≤ n.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using w.apply_nat_le_self k
  · simpa [map_neg_eq_map] using w.apply_nat_le_self k

theorem exists_nat_mul_mem_int_adjoin [CharZero K] {s : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ s) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → (m : K) * x ∈ Algebra.adjoin ℤ s := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, fun m _ => mul_mem (natCast_mem _ m) (Algebra.subset_adjoin hx)⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, fun m ⟨k, hk⟩ => ?_⟩
    have hden : (q.den : K) ≠ 0 := by exact_mod_cast q.den_nz
    have : (m : K) * algebraMap ℚ K q = (k : K) * (q.num : K) := by
      rw [eq_ratCast, Rat.cast_def, hk]
      push_cast
      field_simp
    rw [this]
    exact mul_mem (natCast_mem _ k) (intCast_mem _ q.num)
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a * b, Nat.mul_pos ha hb, fun m hm => ?_⟩
    rw [mul_add]
    exact add_mem (hxa m (dvd_of_mul_right_dvd hm)) (hyb m (dvd_of_mul_left_dvd hm))
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a * b, Nat.mul_pos ha hb, fun m ⟨k, hk⟩ => ?_⟩
    have : (m : K) * (x * y) = (a : K) * x * (((b * k : ℕ) : K) * y) := by
      rw [hk]
      push_cast
      ring
    rw [this]
    exact mul_mem (hxa a dvd_rfl) (hyb _ (dvd_mul_right b k))

theorem exists_adjoin_linear_combination [CharZero K] {B : Type} [Fintype B] (h : B → K) (hh : ∀ β, h β ≠ 0)
    (hdom : ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∃ β, (h β)⁻¹ ∈ O) :
    ∃ c : B → K, (∀ β, c β ∈ Algebra.adjoin ℚ (Set.range h)) ∧ ∑ β, c β * h β = 1 := by
  set A := (Algebra.adjoin ℚ (Set.range h)).toSubring
  have hA : ∀ β, h β ∈ A := fun β => Algebra.subset_adjoin ⟨β, rfl⟩
  let y : B → A := fun β => ⟨h β, hA β⟩
  have hI : Ideal.span (Set.range y) = ⊤ := by
    by_contra hI
    obtain ⟨V, h_loc_752, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    obtain ⟨β, hβ⟩ := hdom V fun q =>
      h_loc_752 (Subalgebra.mem_toSubring.mpr (by simpa using (Algebra.adjoin ℚ (Set.range h)).algebraMap_mem q))
    have hn : h β ∈ V.nonunits := hV ⟨y β, Ideal.subset_span ⟨β, rfl⟩, rfl⟩
    exact (V.mem_nonunits_iff_or.mp hn).elim (hh β) (· hβ)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hI ▸ Submodule.mem_top : (1 : A) ∈ Ideal.span _)
  refine ⟨fun β => c β, fun β => (c β).2, ?_⟩
  simpa [y] using congrArg Subtype.val hc

theorem valuation_bound_of_generator_bounds {B : Type} (h : B → K) {x : K} (hx : x ∈ Algebra.adjoin ℤ (Set.range h)) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] (z : FieldValuedPoint K F) (w : AbsoluteValue F ℝ), (∀ β, h β ∈ z.A) →
      (∀ β, w (z.val (h β)) ≤ 1) → x ∈ z.A ∧ w (z.val x) ≤ M := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨β, rfl⟩ := hx
    exact ⟨1, fun F _ z w hA hw => ⟨hA β, by exact_mod_cast hw β⟩⟩
  | algebraMap n =>
    refine ⟨n.natAbs, fun F _ z w _ _ => ⟨by simp, ?_⟩⟩
    rw [eq_intCast, val_int_cast]
    exact abs_int_cast_le w n
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, fun F _ z w hA hw => ?_⟩
    obtain ⟨hxA, hxw⟩ := ha F z w hA hw
    obtain ⟨hyA, hyw⟩ := hb F z w hA hw
    refine ⟨add_mem hxA hyA, ?_⟩
    rw [has_value_at_add z hxA hyA]
    push_cast
    exact (w.add_le _ _).trans (add_le_add hxw hyw)
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * b, fun F _ z w hA hw => ?_⟩
    obtain ⟨hxA, hxw⟩ := ha F z w hA hw
    obtain ⟨hyA, hyw⟩ := hb F z w hA hw
    refine ⟨mul_mem hxA hyA, ?_⟩
    rw [residue_congr_mul z hxA hyA, map_mul]
    push_cast
    exact mul_le_mul hxw hyw (w.nonneg _) (Nat.cast_nonneg _)

end ValuedAbsoluteValues

open ValuedAbsoluteValues in
theorem absolute_value_valuation_criterion_3 : bombieri_lang_property := by
  intro K B _ _ _ g f hg hdom
  by_cases hf : f = 0
  · refine ⟨∅, 1, 0, one_pos, fun F _ _ z _ w => ?_⟩
    rw [hf, ← Int.cast_zero, val_int_cast]
    simp
  set h : B → K := fun β => g β / f with h_loc_9194
  have hh : ∀ β, h β ≠ 0 := fun β => div_ne_zero (hg β) hf
  obtain ⟨c, hc, hsum⟩ := exists_adjoin_linear_combination h hh fun O hO => by
    obtain ⟨β, hβ⟩ := hdom O hO
    exact ⟨β, by simpa [h, inv_div] using hβ⟩
  choose n hn hnc using fun β => exists_nat_mul_mem_int_adjoin (hc β)
  set N := ∏ β, n β
  have hN : 0 < N := Finset.prod_pos fun β _ => hn β
  have hle_103 : ∀ β, (N : K) * c β ∈ Algebra.adjoin ℤ (Set.range h) :=
    fun β => hnc β N (Finset.dvd_prod_of_mem n (Finset.mem_univ β))
  choose M hM using fun β => valuation_bound_of_generator_bounds h (hle_103 β)
  classical
  refine ⟨insert f (insert f⁻¹ (Finset.univ.image g)), N, N + ∑ β, M β, hN, fun F _ _ z hG w => ?_⟩
  have hfA : f ∈ z.A := hG f (by simp)
  have h_mem_2019 : f⁻¹ ∈ z.A := hG _ (by simp)
  have hgA : ∀ β, g β ∈ z.A := fun β => hG _ (by simp)
  have weighted_polynomial_element_1 : ∀ β, h β ∈ z.A := fun β => by simpa [h, div_eq_mul_inv] using mul_mem (hgA β) h_mem_2019
  have hff : z.val f * z.val f⁻¹ = 1 := by
    rw [← residue_congr_mul z hfA h_mem_2019, mul_inv_cancel₀ hf, ← Int.cast_one, val_int_cast, Int.cast_one]
  set S := ⨆ β, w (z.val (g β))
  have h_le_396 : ∀ β, w (z.val (g β)) ≤ S := fun β =>
    le_ciSup (f := fun β => w (z.val (g β))) (Finite.bddAbove_range _) β
  have hS : 0 ≤ S := Real.iSup_nonneg fun β => w.nonneg _
  have ha : 0 < w (z.val f) := w.pos (left_ne_zero_of_mul_eq_one hff)
  have h_le_5601 : w N ≤ N := w.apply_nat_le_self N
  have hC : (N : ℝ) ≤ ((N + ∑ β, M β : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
  have hC' : ((∑ β, M β : ℕ) : ℝ) ≤ ((N + ∑ β, M β : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left _ _
  rcases le_or_gt (w (z.val f)) S with hle | hlt
  · calc w N * w (z.val f) ≤ N * S := mul_le_mul h_le_5601 hle ha.le (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hS
  have hw1 : ∀ β, w (z.val (h β)) ≤ 1 := by
    intro β
    have h_loc_13423 : z.val (h β) = z.val (g β) * z.val f⁻¹ := by
      simp only [h, div_eq_mul_inv]
      exact residue_congr_mul z (hgA β) h_mem_2019
    rw [h_loc_13423, map_mul, eq_inv_of_mul_eq_one_right hff, map_inv₀, ← div_eq_mul_inv, div_le_one ha]
    exact (h_le_396 β).trans hlt.le
  have hK : (N : K) * f = ∑ β, (N : K) * c β * g β := by
    have hhf : ∀ β, h β * f = g β := fun β => div_mul_cancel₀ (g β) hf
    calc (N : K) * f = N * f * ∑ β, c β * h β := by rw [hsum, mul_one]
      _ = ∑ β, (N : K) * c β * (h β * f) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
      _ = _ := by simp only [hhf]
  have hlo_102 : (N : F) * z.val f = ∑ β, z.val ((N : K) * c β) * z.val (g β) := by
    rw [← val_nat_cast z N, ← residue_congr_mul z (natCast_mem _ N) hfA, hK,
      place_val_linear_combination z _ _ fun β => mul_mem (hM β F z w weighted_polynomial_element_1 hw1).1 (hgA β)]
    exact Finset.sum_congr rfl fun β _ => residue_congr_mul z (hM β F z w weighted_polynomial_element_1 hw1).1 (hgA β)
  calc w N * w (z.val f) = w (∑ β, z.val ((N : K) * c β) * z.val (g β)) := by rw [← map_mul, hlo_102]
    _ ≤ ∑ β, w (z.val ((N : K) * c β)) * w (z.val (g β)) := by
      refine (w.sum_le _ _).trans (le_of_eq ?_)
      simp only [map_mul]
    _ ≤ ∑ β, (M β : ℝ) * S := Finset.sum_le_sum fun β _ =>
      mul_le_mul (hM β F z w weighted_polynomial_element_1 hw1).2 (h_le_396 β) (w.nonneg _) (Nat.cast_nonneg _)
    _ = ((∑ β, M β : ℕ) : ℝ) * S := by rw [← Finset.sum_mul]; push_cast; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hC' hS

end w_arith.dyadic_derivation_condition
