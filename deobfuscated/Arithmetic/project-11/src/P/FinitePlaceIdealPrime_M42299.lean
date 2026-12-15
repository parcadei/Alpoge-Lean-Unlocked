import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

section

noncomputable section

namespace ExplicitBounds_1.MarkedSubalgebraFamily

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

def residue_add_char (w : FinitePlace F) : ℕ := ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

theorem nat_cast_mem_iff_residue_char_dvd (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ residue_add_char w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

private theorem residue_char_dvd_abs_norm (w : FinitePlace F) :
    residue_add_char w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
  (nat_cast_mem_iff_residue_char_dvd w _).1 (Ideal.absNorm_mem _)

private theorem one_lt_abs_norm_height_one (w : FinitePlace F) : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem finite_place_ideal_prime (w : FinitePlace F) : (residue_add_char w).Prime := by
  have := w.maximalIdeal.isPrime
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) _).resolve_right fun h ↦ ?_
  have := residue_char_dvd_abs_norm w
  rw [residue_add_char, h, zero_dvd_iff] at this
  exact (one_lt_abs_norm_height_one w).ne_bot this

private theorem residue_char_le_abs_norm (w : FinitePlace F) :
    residue_add_char w ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  Nat.le_of_dvd (zero_lt_one.trans (one_lt_abs_norm_height_one w)) (residue_char_dvd_abs_norm w)

private theorem residue_characteristic_mem_maximal_ideal (w : FinitePlace F) :
    ((residue_add_char w : ℕ) : 𝓞 F) ∈ w.maximalIdeal.asIdeal :=
  (nat_cast_mem_iff_residue_char_dvd w _).2 dvd_rfl

theorem multiplicity_eq_ramification (w : FinitePlace F) :
    multiplicity w.maximalIdeal.asIdeal (Ideal.span {((residue_add_char w : ℕ) : 𝓞 F)}) =
      w.maximalIdeal.asIdeal.ramificationIdx ℤ := by
  have := w.maximalIdeal.isPrime
  have hq : Prime (residue_add_char w : ℤ) := Nat.prime_iff_prime_int.mp (finite_place_ideal_prime w)
  have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(residue_add_char w : ℤ)}) :=
    (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top hq).mpr
      (by simpa using residue_characteristic_mem_maximal_ideal w)
  have is_unit_of_matrix_base_change : (Ideal.span {(residue_add_char w : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((residue_add_char w : ℕ) : 𝓞 F)} := by
    simp [Ideal.map_span]
  have eva_108 : (Ideal.span {(residue_add_char w : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by
    rw [is_unit_of_matrix_base_change, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (finite_place_ideal_prime w).ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ eva_108, is_unit_of_matrix_base_change]

private theorem valuation_mul_norm_pow_eq_one (w : FinitePlace F) {n : ℕ} (hn : n ≠ 0) :
    w (n : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {(n : 𝓞 F)}) = 1 := by
  simpa using FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (n : 𝓞 F)) (Nat.cast_ne_zero.mpr hn)

theorem finite_place_char_eq_inv_norm_pow (w : FinitePlace F) :
    w (residue_add_char w : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^
      w.maximalIdeal.asIdeal.ramificationIdx ℤ)⁻¹ := by
  have h := valuation_mul_norm_pow_eq_one w (finite_place_ideal_prime w).ne_zero
  rw [multiplicity_eq_ramification] at h
  exact eq_inv_of_mul_eq_one_left h

theorem finite_place_value_group (F : Type) [Field F] [NumberField F]
    (w : FinitePlace F) :
    2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
      ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e) := by
  refine ⟨one_lt_abs_norm_height_one w, fun x hx ↦ ?_⟩
  have wed_100 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero wed_100).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ wed_100, NNReal.coe_zpow, NNReal.coe_natCast]

theorem exists_underlying_rational_prime (F : Type) [Field F] [NumberField F] :
    ∃ q : FinitePlace F → ℕ,
    (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
      (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
      (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
    ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 →
      ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m := by
  refine ⟨residue_add_char, fun w ↦ ⟨finite_place_ideal_prime w, residue_char_le_abs_norm w, ?_, ?_, ?_⟩, ?_⟩
  · have := w.maximalIdeal.isPrime
    rw [finite_place_char_eq_inv_norm_pow]
    have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := mod_cast (one_lt_abs_norm_height_one w).le
    refine inv_anti₀ (mod_cast (finite_place_ideal_prime w).pos) ?_
    calc (residue_add_char w : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
          mod_cast residue_char_le_abs_norm w
      _ ≤ _ := le_self_pow₀ hN (Ideal.ramificationIdx_pos _ ℤ).ne'
  · intro q' hq' eva_108
    have hnot : (q' : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
      rw [nat_cast_mem_iff_residue_char_dvd]
      exact fun hd ↦ eva_108 ((Nat.prime_dvd_prime_iff_eq (finite_place_ideal_prime w) hq').mp hd).symm
    have h := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) _).mpr hnot
    rw [FinitePlace.norm_embedding_eq] at h
    simpa using h
  · intro hd
    have := w.maximalIdeal.isPrime
    have hq : Prime (residue_add_char w : ℤ) := Nat.prime_iff_prime_int.mp (finite_place_ideal_prime w)
    have : Algebra.IsUnramifiedAt ℤ w.maximalIdeal.asIdeal :=
      (not_dvd_discr_iff_forall_mem F (𝓞 F) hq).mp hd _ inferInstance
        (by simpa using residue_characteristic_mem_maximal_ideal w)
    rw [finite_place_char_eq_inv_norm_pow, Ideal.ramificationIdx_eq_one w.maximalIdeal.asIdeal ℤ, pow_one]
  · intro m S hm
    classical
    have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hle (w : FinitePlace F) : w (m : F) ≤ 1 := by
      have h := FinitePlace.norm_le_one (K := F) w.maximalIdeal (m : 𝓞 F)
      rwa [map_natCast, FinitePlace.norm_embedding_eq] at h
    have hpos (w : FinitePlace F) : 0 < w (m : F) := FinitePlace.pos_iff.mpr hm0
    set U := S ∪ (FinitePlace.hasFiniteMulSupport hm0).toFinset
    have hp := finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace F ↦ w (m : F))
      (s := U) fun w hw ↦
        Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw))
    have hn : Algebra.norm ℚ (m : F) = (m : ℚ) ^ finrank ℚ F := by
      rw [← map_natCast (algebraMap ℚ F) m, Algebra.norm_algebraMap]
    rw [FinitePlace.prod_eq_inv_abs_norm hm0, hn, abs_of_nonneg (by positivity)] at hp
    have hsum : ∑ w ∈ U, -Real.log (w (m : F)) = finrank ℚ F * Real.log m := by
      rw [Finset.sum_neg_distrib, ← Real.log_prod fun w _ ↦ (hpos w).ne', ← hp]
      push_cast
      rw [Real.log_inv, Real.log_pow, neg_neg]
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun w _ _ ↦ neg_nonneg.mpr (Real.log_nonpos (hpos w).le (hle w))

end ExplicitBounds_1.MarkedSubalgebraFamily
