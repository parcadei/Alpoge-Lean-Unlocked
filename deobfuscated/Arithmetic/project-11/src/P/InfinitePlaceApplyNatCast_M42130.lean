import P.AddLePowAddSucc_M30141
import Mathlib.NumberTheory.Height.NumberField
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {M : Type} [Field M] [NumberField M]

private theorem relative_height_eq_mul_height {n : ℕ} {x : Fin n → M} (hx : x ≠ 0) :
    relativeLogHeight_1 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem exists_nonzero_nat_mul_is_integral {n : ℕ} (y : Fin n → M) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ i, IsIntegral ℤ ((c : M) * y i) := by
  have dependent_of_height_axioms : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).mpr (.of_finite ℚ (y i))
  refine ⟨∏ i, Algebra.natDenominator (y i),
    Finset.prod_ne_zero_iff.mpr fun i _ => (dependent_of_height_axioms i).natDenominator_ne_zero, fun i => ?_⟩
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

omit [NumberField M] in
private theorem infinite_place_apply_nat_cast (w : InfinitePlace M) (c : ℕ) : w (c : M) = c := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem relative_log_height_eq_infinite_prod {n : ℕ} (y : Fin n → M) (j : Fin n) (hj : y j = 1) :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ i, IsIntegral ℤ ((m : M) * y i)) ∧
      relativeLogHeight_1 y = (m : ℝ) * ∏ w : InfinitePlace M, infiniteNorm_1 w y ^ w.mult := by
  obtain ⟨c, hc0, hc⟩ := exists_nonzero_nat_mul_is_integral y
  have hcM : (c : M) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  let a : Fin n → 𝓞 M := fun i => ⟨(c : M) * y i, hc i⟩
  have ha : ∀ i, algebraMap (𝓞 M) M (a i) = (c : M) * y i := fun i => rfl
  have haj : a j = (c : 𝓞 M) := RingOfIntegers.ext (by simp [a, hj])
  have h_mem_2316 : Ideal.span {(c : 𝓞 M)} ≤ Ideal.span (Set.range a) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (haj ▸ Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr h_mem_2316
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff.mp h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hc0 (by exact_mod_cast hB)
  refine ⟨Ideal.absNorm B, hB0, fun i => ?_, ?_⟩
  · have hmem : a i * (Ideal.absNorm B : 𝓞 M) ∈ Ideal.span {(c : 𝓞 M)} :=
      by rw [hB]; exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.absNorm_mem B)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
    have h_le_2318 : algebraMap (𝓞 M) M t * c = (c : M) * y i * (Ideal.absNorm B : ℕ) := by
      have := congrArg (algebraMap (𝓞 M) M) ht
      simpa only [map_mul, map_natCast, ha] using this
    have h_loc_18247 : ((Ideal.absNorm B : ℕ) : M) * y i = algebraMap (𝓞 M) M t :=
      mul_right_cancel₀ hcM (by rw [h_le_2318]; ring)
    rw [h_loc_18247]
    exact RingOfIntegers.isIntegral_coe t
  · have hya : (fun i => algebraMap (𝓞 M) M (a i)) = (c : M) • y := funext fun i => ha i
    have hy0 : y ≠ 0 := fun h => one_ne_zero (hj ▸ congrFun h j)
    have h_loc_23705 : (fun i => algebraMap (𝓞 M) M (a i)) ≠ 0 := by
      rw [hya]; exact smul_ne_zero hcM hy0
    have ha0 : a ≠ 0 := fun h => h_loc_23705 (funext fun i => by simp [h])
    have hN := NumberField.absNorm_mul_finprod_finitePlace_eq_one ha0
    have h_loc_4948 : ((Ideal.absNorm (Ideal.span (Set.range a)) : ℕ) : ℝ) * (Ideal.absNorm B : ℕ) =
        (c : ℝ) ^ Module.finrank ℚ M := by
      rw [← Nat.cast_mul, ← map_mul Ideal.absNorm, ← hB, Ideal.absNorm_span_natCast,
        RingOfIntegers.rank, Nat.cast_pow]
    have h1 : relativeLogHeight_1 y = relativeLogHeight_1 (fun i => algebraMap (𝓞 M) M (a i)) := by
      rw [relative_height_eq_mul_height hy0, relative_height_eq_mul_height h_loc_23705, hya,
        Height.mulHeight_smul_eq_mulHeight _ hcM]
    have h3 : ∏ w : InfinitePlace M, infiniteNorm_1 w (fun i => algebraMap (𝓞 M) M (a i)) ^ w.mult =
        (c : ℝ) ^ Module.finrank ℚ M * ∏ w : InfinitePlace M, infiniteNorm_1 w y ^ w.mult := by
      have hw : ∀ w : InfinitePlace M, infiniteNorm_1 w (fun i => algebraMap (𝓞 M) M (a
          i)) = c * infiniteNorm_1 w y := by
        intro w
        simp only [infiniteNorm_1, ha, map_mul, infinite_place_apply_nat_cast]
        exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg c) _).symm
      simp only [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]
    have h2 : relativeLogHeight_1 (fun i => algebraMap (𝓞 M) M (a i)) =
        (∏ w : InfinitePlace M, infiniteNorm_1 w (fun i => algebraMap (𝓞 M) M (a i)) ^ w.mult) *
          ∏ᶠ v : FinitePlace M, ⨆ i, v (algebraMap (𝓞 M) M (a i)) := rfl
    rw [h1, h2, h3]
    linear_combination (∏ w : InfinitePlace M, infiniteNorm_1 w y ^ w.mult) * ((Ideal.absNorm B : ℕ) :
        ℝ) * hN -
      (∏ w : InfinitePlace M, infiniteNorm_1 w y ^ w.mult) *
        (∏ᶠ v : FinitePlace M, ⨆ i, v (algebraMap (𝓞 M) M (a i))) * h_loc_4948

theorem integer_ring_log_estimate_1 : number_field_place_bound_1 := by
  intro M _ _ n x y hy hyx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hj0 : y j ≠ 0 := hj
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → M, y' = (y j)⁻¹ • y := ⟨_, rfl⟩
  have h_loc_14121 : y' j = 1 := by rw [hy']; simp [hj0]
  obtain ⟨m, hm0, hint, hH⟩ := relative_log_height_eq_infinite_prod y' j h_loc_14121
  have hz : ∀ i, ∃ k : ℤ, (k : ℚ) = Algebra.trace ℚ M ((m : M) * y' i) := fun i => by
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) (F
        := M) (hint i))
    exact ⟨k, by simpa using hk⟩
  choose z hz using hz
  have h_loc_9470 : 0 < Module.finrank ℚ M := Module.finrank_pos
  have h_loc_114 : (z j : ℚ) = (Module.finrank ℚ M : ℚ) * m := by
    rw [hz j, h_loc_14121, mul_one, ← map_natCast (algebraMap ℚ M) m, Algebra.trace_algebraMap,
      nsmul_eq_mul]
  have h_ne_zero_3 : z j ≠ 0 := by
    intro h
    have hpos : (0 : ℚ) < z j := by
      rw [h_loc_114]
      exact mul_pos (Nat.cast_pos.mpr h_loc_9470) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
    rw [h, Int.cast_zero] at hpos
    exact lt_irrefl _ hpos
  have hsum : ∑ i, (x i : ℚ) • ((m : M) * y' i) = 0 := by
    have hs : ∑ i, (x i : ℚ) • ((m : M) * y' i) =
        (m : M) * (y j)⁻¹ * (y ⬝ᵥ fun i => (x i : M)) := by
      simp only [dotProduct, Finset.mul_sum, Rat.smul_def, Rat.cast_intCast, hy', Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, hyx, mul_zero]
  have h_loc_2977 : z ⬝ᵥ x = 0 := by
    have h : ((z ⬝ᵥ x : ℤ) : ℚ) = 0 := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hz]
      calc ∑ i, Algebra.trace ℚ M ((m : M) * y' i) * (x i : ℚ)
          = Algebra.trace ℚ M (∑ i, (x i : ℚ) • ((m : M) * y' i)) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
        _ = 0 := by rw [hsum, map_zero]
    exact_mod_cast h
  have h_ne_zero_1007 : y' ≠ 0 := fun h => one_ne_zero (h_loc_14121 ▸ congrFun h j)
  have hrel : relativeLogHeight_1 y' = relativeLogHeight_1 y := by
    rw [relative_height_eq_mul_height h_ne_zero_1007, relative_height_eq_mul_height hy, hy',
      Height.mulHeight_smul_eq_mulHeight _ (inv_ne_zero hj0)]
  have bounded_field_representation_one : ∀ w : InfinitePlace M, 1 ≤ infiniteNorm_1 w y' := fun w => by
    have hle : w (y' j) ≤ infiniteNorm_1 w y' := by
      unfold infiniteNorm_1
      exact le_ciSup (Finite.bddAbove_range fun i => w (y' i)) j
    rwa [h_loc_14121, map_one] at hle
  have hA : ∀ w : InfinitePlace M, infiniteNorm_1 w y' ≤ ∏ u : InfinitePlace M, infiniteNorm_1 u y' ^ u.mult :=
    fun w => by
      classical
      calc infiniteNorm_1 w y' ≤ infiniteNorm_1 w y' ^ w.mult := le_self_pow₀ (bounded_field_representation_one w) w.mult_ne_zero
        _ ≤ ∏ u : InfinitePlace M, infiniteNorm_1 u y' ^ u.mult := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
          exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (bounded_field_representation_one w)) _)
            (Finset.one_le_prod₀ fun u _ => one_le_pow₀ (bounded_field_representation_one u))
  have hbound : ∀ i, |(z i : ℝ)| ≤ (Module.finrank ℚ M : ℝ) * relativeLogHeight_1 y := fun i => by
    have hC : ((z i : ℤ) : ℂ) = ∑ σ : M →ₐ[ℚ] ℂ, σ ((m : M) * y' i) := by
      rw [← trace_eq_sum_embeddings (E := ℂ), ← hz i]
      simp
    have hσ : ∀ σ : M →ₐ[ℚ] ℂ,
        ‖σ ((m : M) * y' i)‖ ≤ (m : ℝ) * ∏ u : InfinitePlace M, infiniteNorm_1 u y' ^ u.mult := fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      gcongr
      calc ‖σ (y' i)‖ = (InfinitePlace.mk σ.toRingHom) (y' i) := rfl
        _ ≤ infiniteNorm_1 (InfinitePlace.mk σ.toRingHom) y' := by
          unfold infiniteNorm_1
          exact le_ciSup (Finite.bddAbove_range fun k => (InfinitePlace.mk σ.toRingHom) (y' k)) i
        _ ≤ _ := hA _
    rw [← Complex.norm_intCast, hC]
    calc ‖∑ σ : M →ₐ[ℚ] ℂ, σ ((m : M) * y' i)‖ ≤ ∑ σ : M →ₐ[ℚ] ℂ, ‖σ ((m : M) * y' i)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : M →ₐ[ℚ] ℂ, (m : ℝ) * ∏ u : InfinitePlace M, infiniteNorm_1 u y' ^ u.mult :=
          Finset.sum_le_sum fun σ _ => hσ σ
      _ = (Module.finrank ℚ M : ℝ) * relativeLogHeight_1 y := by
          rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, ← hrel, hH]
  have h_loc_22043 : integer_vector_height z ≤ (Module.finrank ℚ M : ℝ) * relativeLogHeight_1 y := by
    have : Nonempty (Fin n) := ⟨j⟩
    unfold integer_vector_height
    exact ciSup_le hbound
  have h_loc_9071 : 0 < integer_vector_height z := by
    unfold integer_vector_height
    exact lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr h_ne_zero_3)) (le_ciSup
        (Finite.bddAbove_range fun i => |(z i : ℝ)|) j)
  have h_lt_241 : 0 < relativeLogHeight_1 y := by
    rw [relative_height_eq_mul_height hy]
    exact Height.mulHeight_pos _
  have hd : (0 : ℝ) < Module.finrank ℚ M := Nat.cast_pos.mpr h_loc_9470
  refine ⟨z, fun h => h_ne_zero_3 (congrFun h j), h_loc_2977, ?_⟩
  calc Real.log (integer_vector_height z) ≤ Real.log ((Module.finrank ℚ M : ℝ) * relativeLogHeight_1 y) :=
        Real.log_le_log h_loc_9071 h_loc_22043
    _ = (Module.finrank ℚ M : ℝ) * affineHeight_1 y + Real.log (Module.finrank ℚ M) := by
        rw [Real.log_mul hd.ne' h_lt_241.ne', affineHeight_1, mul_div_cancel₀ _ hd.ne', add_comm]

end ExplicitBounds_1.EffectiveSubspace_1
