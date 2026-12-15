import Mathlib
set_option autoImplicit false

namespace CanonicalHeights_1.P.Pad_200
open NumberField Module
theorem den {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K) (o : ι) (h : y o = 1) :
    ∃ N : ℕ, 0 < N ∧ N ≤ Height.mulHeight y ∧ ∀ i, IsIntegral ℤ (N * y i) := by
  obtain ⟨⟨b, bounded_rename_monomial_mul_var⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) y
  choose a ha using hb
  have ha : ∀ i, (a i : K) = b * y i := fun i => (ha i).trans (Algebra.smul_def _ _)
  have exi_122 : b ≠ 0 := nonZeroDivisors.ne_zero bounded_rename_monomial_mul_var
  have augmented_witt_coordinate : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 exi_122
  have finite_maximal_orbit_subsets : a o = b := RingOfIntegers.ext (by rw [ha, h, mul_one])
  have a0 : a ≠ 0 := fun z => exi_122 (finite_maximal_orbit_subsets.symm.trans (congrFun z o))
  obtain ⟨J, blo_104⟩ : Ideal.span (Set.range a) ∣ Ideal.span {b} := Ideal.dvd_span_singleton.2 (Ideal.subset_span ⟨o, finite_maximal_orbit_subsets⟩)
  have nm : (Algebra.norm ℤ b).natAbs = Ideal.absNorm (Ideal.span (Set.range a)) * Ideal.absNorm J := by rw [← Ideal.absNorm_span_singleton, blo_104, map_mul]
  refine ⟨Ideal.absNorm J, Nat.pos_of_ne_zero (right_ne_zero_of_mul (nm.symm.trans_ne (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 exi_122)))), ?_, fun i => ?_⟩
  · have e : (b : K) • y = fun i => (a i : K) := funext fun i => (ha i).symm
    have f := absNorm_mul_finprod_finitePlace_eq_one a0
    have g : ((Ideal.absNorm (Ideal.span (Set.range a)) * Ideal.absNorm J : ℕ) : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (a i : K)) ^ v.mult := by
      rw [← nm, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int, ← InfinitePlace.prod_eq_abs_norm]
      refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg _ _) _) fun v _ => pow_le_pow_left₀ (apply_nonneg _ _) ?_ _
      exact finite_maximal_orbit_subsets ▸ le_ciSup (f := fun i => v (a i : K)) (Set.finite_range _).bddAbove o
    rw [← Height.mulHeight_smul_eq_mulHeight y augmented_witt_coordinate, e, mulHeight_eq fun z => augmented_witt_coordinate (finite_maximal_orbit_subsets ▸ congrFun z o)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right g (pos_of_mul_pos_right (f.symm ▸ one_pos) (Nat.cast_nonneg _)).le)
    rw [Nat.cast_mul, mul_right_comm, f, one_mul]
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (blo_104.ge (Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.absNorm_mem J)))
    have := congrArg (algebraMap (𝓞 K) K) hc
    rw [map_mul, map_mul, map_natCast, show algebraMap (𝓞 K) K (a i) = _ from ha i, mul_assoc] at this
    rw [mul_comm, mul_left_cancel₀ augmented_witt_coordinate this]
    exact c.isIntegral_coe
theorem abs_le_one_of_is_integral {L : Type} [Field L] {v : AbsoluteValue L ℝ} (n : IsNonarchimedean v) {z : L} (h : IsIntegral ℤ z) : v z ≤ 1 := not_lt.1 fun g => by
  obtain ⟨p, m, e⟩ := h
  rw [m.as_sum, ← Polynomial.aeval_def] at e
  simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast] at e
  rcases (Finset.range p.natDegree).eq_empty_or_nonempty with q | q
  · rw [q, Finset.range_eq_empty_iff.1 q] at e
    simp at e
  · obtain ⟨i, l, u⟩ := n.finset_image_add_of_nonempty (fun i => (p.coeff i : L) * z ^ i) q
    rw [← neg_eq_of_add_eq_zero_right e, v.map_neg, map_pow, map_mul, map_pow] at u
    exact (u.trans (mul_le_of_le_one_left (by positivity) (n.apply_intCast_le_one (by simp) v.map_one v.map_neg))).not_gt (pow_lt_pow_right₀ g (Finset.mem_range.1 l))
theorem prime_specialization_of_uniformizer {ι : Type} [Finite ι] (k : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ k] (x : ι → AlgebraicClosure ℚ) (o : ι) (h : x o = 1) (m : ∀ i, x i ∈ k)
    (H : (ι → AlgebraicClosure ℚ) → ℝ) (he : ∀ (F : Type) [Field F] [NumberField F] (j : F →+* AlgebraicClosure ℚ) (y : ι → F), H (j ∘ y) = Height.logHeight y / finrank ℚ F) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ finrank ℚ k * H x ∧ ∀ v : AbsoluteValue (AlgebraicClosure ℚ) ℝ, IsNonarchimedean v → v N = 1 → ∀ i, v (x i) ≤ 1 := by
  have : NumberField k := NumberField.mk
  obtain ⟨N, is_compatible_lie_extension, l, it⟩ := den (fun i => (⟨x i, m i⟩ : k)) o (Subtype.ext h)
  have e : H x = Height.logHeight (fun i => (⟨x i, m i⟩ : k)) / finrank ℚ k := he k (algebraMap k _) fun i => ⟨x i, m i⟩
  refine ⟨N, is_compatible_lie_extension, ?_, fun v n u i => ?_⟩
  · rw [e, mul_div_cancel₀ _ (Nat.cast_pos.2 finrank_pos).ne', Height.logHeight_eq_log_mulHeight]
    exact Real.log_le_log (Nat.cast_pos.2 is_compatible_lie_extension) l
  · have := abs_le_one_of_is_integral n (map_isIntegral_int (algebraMap k (AlgebraicClosure ℚ)) (it i))
    rwa [map_mul, map_natCast, map_mul, u, one_mul] at this
end CanonicalHeights_1.P.Pad_200
