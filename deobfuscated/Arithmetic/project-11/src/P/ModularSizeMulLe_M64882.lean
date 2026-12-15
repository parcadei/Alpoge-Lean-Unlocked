import P.LogResidueNorm_M68960
import P.HouseLeOfForallInfinitePlace_M34463
import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open _root_.NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem modular_size_mul_le (x y : 𝓞 F) : w_arith.translated_modular_norm.lie_hom_of_commutator (x * y) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x + w_arith.translated_modular_norm.lie_hom_of_commutator y := by
  rw [w_arith.translated_modular_norm.lie_hom_of_commutator, w_arith.translated_modular_norm.lie_hom_of_commutator, w_arith.translated_modular_norm.lie_hom_of_commutator, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · push_cast
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem modular_norm_bound (x y : 𝓞 F) : w_arith.translated_modular_norm.lie_hom_of_commutator (x + y) ≤ max (w_arith.translated_modular_norm.lie_hom_of_commutator x) (w_arith.translated_modular_norm.lie_hom_of_commutator y) + 1 := by
  wlog hxy : house (x : F) ≤ house (y : F) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (not_le.1 hxy).le
  have h : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := by
    have := le_max_left 1 (house (y : F))
    refine max_le (by linarith) ?_
    push_cast
    linarith [house_add_le (x : F) y, le_max_right 1 (house (y : F))]
  calc w_arith.translated_modular_norm.lie_hom_of_commutator (x + y) ≤ Real.log (2 * max 1 (house (y : F))) :=
        Real.log_le_log (by positivity) h
    _ = Real.log 2 + w_arith.translated_modular_norm.lie_hom_of_commutator y := Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (w_arith.translated_modular_norm.lie_hom_of_commutator x) (w_arith.translated_modular_norm.lie_hom_of_commutator y) + 1 :=
        by linarith [le_max_right (w_arith.translated_modular_norm.lie_hom_of_commutator x) (w_arith.translated_modular_norm.lie_hom_of_commutator y), Real.log_two_lt_d9]

theorem norm_neg_2 (x : 𝓞 F) : w_arith.translated_modular_norm.lie_hom_of_commutator (-x) = w_arith.translated_modular_norm.lie_hom_of_commutator x := by
  simp [w_arith.translated_modular_norm.lie_hom_of_commutator, house]

theorem translated_norm_rank_bound (x y : 𝓞 F) (hy : y ≠ 0) :
    w_arith.translated_modular_norm.lie_hom_of_commutator x ≤ w_arith.translated_modular_norm.lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * w_arith.translated_modular_norm.lie_hom_of_commutator y := by
  set M := max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)
  have hN : 1 ≤ ‖Algebra.norm ℚ (y : F)‖ := by
    rw [← Algebra.coe_norm_int]
    simpa [Int.norm_eq_abs] using NumberFieldNorm_2.absolute_norm_at_least_one hy
  have hM : house (x : F) ≤ M := by
    refine NumberFieldNorm_2.house_le_of_forall_norm_le_1 _ (by positivity) fun σ => ?_
    calc ‖σ x‖ ≤ ‖σ x‖ * (‖σ y‖ * house (y : F) ^ (finrank ℚ F - 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) (hN.trans (norm_norm_le_norm_mul_house_pow _ σ))
      _ = ‖σ ((x * y : 𝓞 F) : F)‖ * house (y : F) ^ (finrank ℚ F - 1) := by
          push_cast
          rw [map_mul, norm_mul, mul_assoc]
      _ ≤ M := mul_le_mul ((norm_embedding_le_house _ σ).trans (le_max_right _ _))
          (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _) (pow_nonneg (house_nonneg _) _)
          (by positivity)
  rw [w_arith.translated_modular_norm.lie_hom_of_commutator, w_arith.translated_modular_norm.lie_hom_of_commutator, w_arith.translated_modular_norm.lie_hom_of_commutator, ← Nat.cast_pred finrank_pos, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))) hM)

theorem translated_modular_norm_one : w_arith.translated_modular_norm.lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [w_arith.translated_modular_norm.lie_hom_of_commutator, h]

theorem height_pow_le_mul (x : 𝓞 F) (k : ℕ) : w_arith.translated_modular_norm.lie_hom_of_commutator (x ^ k) ≤ k * w_arith.translated_modular_norm.lie_hom_of_commutator x := by
  rw [w_arith.translated_modular_norm.lie_hom_of_commutator, w_arith.translated_modular_norm.lie_hom_of_commutator, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _

theorem local_log_norm_prod_pow {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    w_arith.translated_modular_norm.lie_hom_of_commutator (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * w_arith.translated_modular_norm.lie_hom_of_commutator (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, translated_modular_norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [modular_size_mul_le (u a ^ k a) (∏ j ∈ s, u j ^ k j), height_pow_le_mul (u a) (k a)]

theorem height_le_of_archimedean_bounds (x : 𝓞 F) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : w_arith.translated_modular_norm.lie_hom_of_commutator x ≤ s := by
  rw [w_arith.translated_modular_norm.lie_hom_of_commutator, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs)
    (NumberFieldNorm_2.house_le_of_forall_infinite_place_2 _ _ (Real.exp_pos s).le h)

theorem log_absolute_value_le_height (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ w_arith.translated_modular_norm.lie_hom_of_commutator x :=
  Real.log_le_log (w.pos_iff.2 (by exact_mod_cast hx))
    ((NumberFieldNorm_2.infinite_place_apply_le_house w _).trans (le_max_right _ _))

theorem sum_log_infinite_places_eq_log_norm (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = log_residue_norm x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [log_residue_norm, ← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun w _ => pow_ne_zero _ (w.pos_iff.2 hx').ne']
  simp [Real.log_pow]

theorem norm_le_finrank_mul (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ finrank ℚ F * w_arith.translated_modular_norm.lie_hom_of_commutator x := by
  refine ⟨Real.log_nonneg (NumberFieldNorm_2.absolute_norm_at_least_one hx), ?_⟩
  rw [← sum_log_infinite_places_eq_log_norm x hx, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (log_absolute_value_le_height x hx w) (Nat.cast_nonneg _)

theorem log_residue_norm_eq_log_principal_norm (x : 𝓞 F) :
    log_residue_norm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [log_residue_norm, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem log_residue_norm_mul (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) :
    log_residue_norm (x * y) = log_residue_norm x + log_residue_norm y := by
  have h1 := NumberFieldNorm_2.absolute_norm_at_least_one hx
  have h2 := NumberFieldNorm_2.absolute_norm_at_least_one hy
  rw [log_residue_norm, map_mul, Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
    log_residue_norm, log_residue_norm]

theorem log_residue_norm_prod_pow {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    log_residue_norm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * log_residue_norm (u j) := by
  have h j := NumberFieldNorm_2.absolute_norm_at_least_one (hu j)
  simp only [log_residue_norm, map_prod, map_pow, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  rw [Real.log_prod fun j _ => by have := h j; positivity]
  simp [Real.log_pow]

theorem log_height_int_cast (n : ℤ) : w_arith.translated_modular_norm.lie_hom_of_commutator (n : 𝓞 F) = w_arith.derivation_finset_prod n := by
  simp [w_arith.translated_modular_norm.lie_hom_of_commutator, w_arith.derivation_finset_prod, house_intCast]

theorem log_residue_norm_int_cast (n : ℤ) : log_residue_norm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  rw [log_residue_norm, ← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

theorem int_log_eq_log_abs (n : ℤ) (hn : n ≠ 0) : w_arith.derivation_finset_prod n = Real.log |(n : ℝ)| := by
  rw [w_arith.derivation_finset_prod, max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem log_abs_int_le (n : ℤ) : Real.log |(n : ℝ)| ≤ w_arith.derivation_finset_prod n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [w_arith.derivation_finset_prod]
  · rw [int_log_eq_log_abs n hn]

theorem integer_power_height_le (x : ℤ) (k : ℕ) : w_arith.derivation_finset_prod (x ^ k) ≤ k * w_arith.derivation_finset_prod x := by
  rw [w_arith.derivation_finset_prod, w_arith.derivation_finset_prod, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

end ExplicitBounds_1.NumberFieldIdeals_2
