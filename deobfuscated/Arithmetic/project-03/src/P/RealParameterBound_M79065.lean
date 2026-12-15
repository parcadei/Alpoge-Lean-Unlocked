module
public import P.UniformIdealGrowth_M87805

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField NumberField.mixedEmbedding Height Module IsDedekindDomain Real
open scoped NNReal ENNReal nonZeroDivisors

variable {L : Type} [Field L] [NumberField L]

private lemma minkowski_bound_le :
    minkowskiBound L 1 ≤ ((NNReal.sqrt (discr L).natAbs * 2 ^ finrank ℚ L : ℝ≥0) : ℝ≥0∞) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
    ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show (NNReal.sqrt (discr L).natAbs : ℝ≥0∞) = (1 : ℝ≥0∞) * NNReal.sqrt (discr L).natAbs by
      rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rw [← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, NNReal.coe_natCast, Nat.cast_natAbs,
      Int.cast_abs]

private lemma exists_small_integral_primitive_element :
    ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      ∀ w : InfinitePlace L, w θ ≤ 2 ^ (finrank ℚ L + 2) * |(discr L : ℝ)| := by
  set N := (discr L).natAbs with hN
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero L))
  have h_loc_19003 : |(discr L : ℝ)| = N := by rw [hN, Nat.cast_natAbs, Int.cast_abs]
  set B : ℝ≥0 := NNReal.sqrt N * 2 ^ finrank ℚ L + 1 with hB
  have h_le_1496 : minkowskiBound L 1 < B := by
    refine lt_of_le_of_lt minkowski_bound_le (ENNReal.coe_lt_coe.mpr ?_)
    rw [hB]
    exact lt_add_one _
  have hB1 : (1 : ℝ≥0) ≤ B := le_add_self
  have hsq : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq (by linarith)
  have h_loc_22652 : (B : ℝ) + 1 ≤ 2 ^ (finrank ℚ L + 2) * N := by
    have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ L := one_le_pow₀ (by norm_num)
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 ^ finrank ℚ L)]
  rw [h_loc_19003]
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace L))
  rcases w₀.isReal_or_isComplex with hw | hw
  · have h : minkowskiBound L 1 < convexBodyLTFactor L * B :=
      calc minkowskiBound L 1 < B := h_le_1496
        _ = 1 * B := (one_mul _).symm
        _ ≤ convexBodyLTFactor L * B := by gcongr; exact_mod_cast one_le_convexBodyLTFactor L
    obtain ⟨θ, hθ, h_loc_11197⟩ := exists_primitive_element_lt_of_isReal L hw h
    refine ⟨θ, hθ, fun w => ?_⟩
    have h1 := h_loc_11197 w
    rw [max_eq_left hB1] at h1
    linarith
  · have h : minkowskiBound L 1 < convexBodyLT'Factor L * B :=
      calc minkowskiBound L 1 < B := h_le_1496
        _ = 1 * B := (one_mul _).symm
        _ ≤ convexBodyLT'Factor L * B := by gcongr; exact_mod_cast one_le_convexBodyLT'Factor L
    obtain ⟨θ, hθ, h_loc_11197⟩ := exists_primitive_element_lt_of_isComplex L hw h
    refine ⟨θ, hθ, fun w => ?_⟩
    have h1 := h_loc_11197 w
    have h2 : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ 1 + B :=
      calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt ((1 + B) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [B.2])
        _ = 1 + B := Real.sqrt_sq (by positivity)
    linarith

private lemma algebra_map_mem_fractional_ideal {r : 𝓞 L} {I : Ideal (𝓞 L)} :
    algebraMap (𝓞 L) L r ∈ (I : FractionalIdeal (𝓞 L)⁰ L) ↔ r ∈ I := by
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨x', hx', h⟩
    rwa [← IsFractionRing.injective (𝓞 L) L h]
  · intro h
    exact ⟨r, h, rfl⟩

private lemma mem_fractional_span_univ {ι : Type} [Fintype ι] (t : ι → L) (a : ι) :
    t a ∈ FractionalIdeal.spanFinset (𝓞 L) Finset.univ t := by
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.spanFinset_coe]
  exact Submodule.subset_span ⟨a, Finset.mem_coe.mpr (Finset.mem_univ a), rfl⟩

private lemma exists_local_primitive_multiplier {ι : Type} [Finite ι] (t : ι → L) (ht : t ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ x : L, (∀ a, x * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) ∧
      ∃ a, x * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := by
  have := Fintype.ofFinite ι
  set I := FractionalIdeal.spanFinset (𝓞 L) Finset.univ t with h_arg_6165
  have hI : I ≠ 0 := by
    rw [FractionalIdeal.spanFinset_ne_zero]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp ht
    exact ⟨a, Finset.mem_univ a, ha⟩
  have hinv : ∀ x ∈ I⁻¹, ∀ a, x * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := fun x hx a =>
    (FractionalIdeal.mem_inv_iff hI).mp hx _ (mem_fractional_span_univ t a)
  by_contra! h
  have hle : I⁻¹ * I ≤ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [FractionalIdeal.mul_le]
    intro x hx y hy
    have hy' : y ∈ Submodule.span (𝓞 L) (t '' (Finset.univ : Finset ι)) := by
      rw [← FractionalIdeal.spanFinset_coe, FractionalIdeal.mem_coe]; exact hy
    rw [← FractionalIdeal.mem_coe]
    refine Submodule.span_induction (p := fun y _ =>
      x * y ∈ ((w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L)) ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨a, -, rfl⟩
      exact h x (hinv x hx) a
    · simp
    · intro y z _ _ hy hz
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
    · intro c y _ hy
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  rw [inv_mul_cancel₀ hI, ← FractionalIdeal.coeIdeal_top,
    FractionalIdeal.coeIdeal_le_coeIdeal L] at hle
  exact w.isPrime.ne_top (top_le_iff.mp hle)

private lemma exists_prime_separator (W : Finset (HeightOneSpectrum (𝓞 L)))
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ e : 𝓞 L, e ∉ w.asIdeal ∧ ∀ w' ∈ W, w' ≠ w → e ∈ w'.asIdeal := by
  classical
  have hle : ¬ (∏ w' ∈ W.erase w, w'.asIdeal) ≤ w.asIdeal := by
    intro h
    obtain ⟨w', hw', hle⟩ := (Ideal.IsPrime.prod_le w.isPrime).mp h
    have heq : w'.asIdeal = w.asIdeal := w'.isMaximal.eq_of_le w.isPrime.ne_top hle
    exact (Finset.mem_erase.mp hw').1 (HeightOneSpectrum.ext heq)
  obtain ⟨e, h_mem_2474, h_loc_21868⟩ := SetLike.not_le_iff_exists.mp hle
  refine ⟨e, h_loc_21868, fun w' hw' eva_108 => ?_⟩
  exact (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_erase.mpr ⟨eva_108, hw'⟩))) h_mem_2474

private lemma exists_simultaneous_primitive_multiplier {ι : Type} [Finite ι] (t : ι → L) (ht : t ≠ 0)
    (W : Finset (HeightOneSpectrum (𝓞 L))) :
    ∃ s₀ : L, (∀ a, s₀ * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) ∧
      ∀ w ∈ W, ∃ a, s₀ * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := by
  classical
  choose x hx a hxa using exists_local_primitive_multiplier t ht
  choose e he h_loc_21868 using exists_prime_separator W
  refine ⟨∑ w ∈ W, (e w : L) * x w, fun b => ?_, fun w hw => ⟨a w, fun hmem => ?_⟩⟩
  · rw [← FractionalIdeal.mem_coe, Finset.sum_mul]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ ((FractionalIdeal.mem_coe).mpr (hx w b))
  · apply hxa w
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp (hx w (a w))
    have h_mem_588 : ∀ w' ∈ W.erase w, (e w' : L) * x w' * t (a w) ∈
        ((w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) := by
      intro w' hw'
      obtain ⟨z', hz'⟩ := (FractionalIdeal.mem_one_iff _).mp (hx w' (a w))
      rw [FractionalIdeal.mem_coe, mul_assoc, ← hz', ← map_mul,
        algebra_map_mem_fractional_ideal]
      exact Ideal.mul_mem_right _ _ (h_loc_21868 w' w hw (Ne.symm (Finset.mem_erase.mp hw').1))
    rw [Finset.sum_mul, ← Finset.add_sum_erase W _ hw] at hmem
    have h_loc_15793 : (e w : L) * x w * t (a w) ∈
        ((w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) := by
      have := Submodule.sub_mem _ ((FractionalIdeal.mem_coe).mpr hmem)
        (Submodule.sum_mem _ fun w' hw' => h_mem_588 w' hw')
      simpa using this
    rw [FractionalIdeal.mem_coe, mul_assoc, ← hz, ← map_mul,
      algebra_map_mem_fractional_ideal] at h_loc_15793
    rw [← hz, algebra_map_mem_fractional_ideal]
    exact ((w.isPrime.mem_or_mem h_loc_15793).resolve_left (he w))

private lemma integral_scaling_avoid_primes {ι : Type} (t : ι → L)
    (W : Finset (HeightOneSpectrum (𝓞 L))) (s₀ : L)
    (hs₀ : ∀ a, s₀ * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L))
    (h_arg_14625 : ∀ w ∈ W, ∃ a, s₀ * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L))
    (M : ℕ) (hM : 0 < M) (hM1 : ∀ a, (M : L) * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L))
    (h_loc_5772 : ∀ w ∈ W, ∀ a, (M : L) * t a ∈ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L))
    (θ : 𝓞 L) (hθ : IntermediateField.adjoin ℚ {(θ : L)} = ⊤) :
    ∃ s : L, s ≠ 0 ∧ (∀ a, s * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) ∧
      (∀ w ∈ W, ∃ a, s * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)) ∧
      ∀ w : InfinitePlace L, w s ≤ finrank ℚ L * M * max 1 (w θ) ^ finrank ℚ L := by
  have h_loc_9351 : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  have hadj : Algebra.adjoin ℚ {(θ : L)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_9351.isAlgebraic, hθ,
      IntermediateField.top_toSubalgebra]
  set pb := PowerBasis.ofAdjoinEqTop h_loc_9351 hadj with hpb
  have hdim : pb.dim = finrank ℚ L := pb.finrank.symm
  have hbasis : ∀ i, pb.basis i = (θ : L) ^ (i : ℕ) := fun i => by
    rw [pb.coe_basis]
    rfl
  set r := pb.basis.repr s₀ with hr
  set s : L := ∑ i, ((M : ℚ) * Int.fract (r i / M)) • (θ : L) ^ (i : ℕ) with hs
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_loc_1725 : s₀ = ∑ i, r i • (θ : L) ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr s₀]
    simp only [hbasis]
    rfl
  have hdiff : s₀ - s = ∑ i, ((⌊r i / M⌋ : ℤ) : L) * ((M : L) * (θ : L) ^ (i : ℕ)) := by
    rw [h_loc_1725, hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, Rat.smul_def]
    have h : r i - (M : ℚ) * Int.fract (r i / M) = (⌊r i / M⌋ : ℚ) * M := by
      rw [Int.fract]
      field_simp
      ring
    rw [h]
    push_cast
    ring
  have h_loc_17718 : ∀ J : FractionalIdeal (𝓞 L)⁰ L, (∀ a, (M : L) * t a ∈ J) →
      ∀ a, (s₀ - s) * t a ∈ J := by
    intro J blo_104 a
    rw [hdiff, Finset.sum_mul, ← FractionalIdeal.mem_coe]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h : ((⌊r i / M⌋ : ℤ) : L) * ((M : L) * (θ : L) ^ (i : ℕ)) * t a =
        (⌊r i / M⌋ : ℤ) • ((θ ^ (i : ℕ) : 𝓞 L) • ((M : L) * t a)) := by
      rw [zsmul_eq_mul, Algebra.smul_def, map_pow]
      ring_nf
    rw [h]
    exact Submodule.smul_of_tower_mem _ _
      (Submodule.smul_mem _ _ ((FractionalIdeal.mem_coe).mpr (blo_104 a)))
  have hint : ∀ a, s * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
    intro a
    have h : s * t a = s₀ * t a - (s₀ - s) * t a := by ring
    rw [h, ← FractionalIdeal.mem_coe]
    exact Submodule.sub_mem _ ((FractionalIdeal.mem_coe).mpr (hs₀ a))
      ((FractionalIdeal.mem_coe).mpr (h_loc_17718 1 hM1 a))
  have hW : ∀ w ∈ W, ∃ a, s * t a ∉ (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := by
    intro w hw
    obtain ⟨a, ha⟩ := h_arg_14625 w hw
    refine ⟨a, fun hsa => ha ?_⟩
    have h : s₀ * t a = s * t a + (s₀ - s) * t a := by ring
    rw [h, ← FractionalIdeal.mem_coe]
    exact Submodule.add_mem _ ((FractionalIdeal.mem_coe).mpr hsa)
      ((FractionalIdeal.mem_coe).mpr (h_loc_17718 _ (h_loc_5772 w hw) a))
  have hn1 : 1 ≤ finrank ℚ L := Module.finrank_pos
  have hsize : ∀ w : InfinitePlace L, w s ≤ finrank ℚ L * M * max 1 (w θ) ^ finrank ℚ L := by
    intro w
    have h_loc_5629 : ∀ i : Fin pb.dim, w.1 (((M : ℚ) * Int.fract (r i / M)) • (θ : L) ^ (i : ℕ)) ≤
        M * max 1 (w θ) ^ finrank ℚ L := by
      intro i
      rw [Rat.smul_def, map_mul, map_pow]
      have hq : w.1 (((M : ℚ) * Int.fract (r i / M) : ℚ) : L) ≤ M := by
        have h := InfinitePlace.map_ratCast w ((M : ℚ) * Int.fract (r i / M))
        change w.1 _ = _ at h
        rw [h, ← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs]
        have hq' : |(M : ℚ) * Int.fract (r i / M)| ≤ M := by
          rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))]
          nlinarith [Int.fract_nonneg (r i / M), Int.fract_lt_one (r i / M),
            (Nat.cast_nonneg M : (0 : ℚ) ≤ M)]
        exact_mod_cast hq'
      have h_le_4756 : w.1 (θ : L) ^ (i : ℕ) ≤ max 1 (w θ) ^ finrank ℚ L := by
        calc w.1 (θ : L) ^ (i : ℕ) ≤ max 1 (w θ) ^ (i : ℕ) :=
              pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (le_max_right _ _) _
          _ ≤ max 1 (w θ) ^ finrank ℚ L :=
              pow_le_pow_right₀ (le_max_left _ _) (by rw [← hdim]; exact i.2.le)
      exact mul_le_mul hq h_le_4756 (pow_nonneg (AbsoluteValue.nonneg _ _) _) (by positivity)
    calc w s = w.1 s := rfl
      _ ≤ ∑ i, w.1 (((M : ℚ) * Int.fract (r i / M)) • (θ : L) ^ (i : ℕ)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _i : Fin pb.dim, (M : ℝ) * max 1 (w θ) ^ finrank ℚ L :=
          Finset.sum_le_sum fun i _ => h_loc_5629 i
      _ = finrank ℚ L * M * max 1 (w θ) ^ finrank ℚ L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
          ring
  by_cases h0 : s = 0
  · refine ⟨M, by exact_mod_cast hM.ne', hM1, fun w hw => ?_, fun w => ?_⟩
    · obtain ⟨a, ha⟩ := hW w hw
      rw [h0, zero_mul] at ha
      exact absurd ((FractionalIdeal.mem_coe).mp (Submodule.zero_mem _)) ha
    · have h := InfinitePlace.map_ratCast w (M : ℚ)
      rw [Rat.cast_natCast, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_natCast,
        Nat.abs_cast] at h
      rw [h]
      have h1 : (1 : ℝ) ≤ max 1 (w θ) ^ finrank ℚ L := one_le_pow₀ (le_max_left _ _)
      have h2 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast hn1
      have first_period_eq : (0 : ℝ) ≤ M := by positivity
      nlinarith [mul_le_mul h2 h1 zero_le_one (by positivity)]
  · exact ⟨s, h0, hint, hW, hsize⟩

private lemma log_height_le_infinite_sum_add (s : L) {y : L} (hy : y ≠ 0)
    (hsy : s * y ∈ (1 : FractionalIdeal (𝓞 L)⁰ L)) :
    logHeight₁ s ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w s) + 2 * logHeight₁ y := by
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp hsy
  have h1 : logHeight₁ s ≤ logHeight₁ (s * y) + logHeight₁ y := by
    calc logHeight₁ s = logHeight₁ ((s * y) * y⁻¹) := by rw [mul_inv_cancel_right₀ hy]
      _ ≤ logHeight₁ (s * y) + logHeight₁ y⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (s * y) + logHeight₁ y := by rw [logHeight₁_inv]
  have h2 : logHeight₁ (s * y) ≤
      ∑ w : InfinitePlace L, (w.mult : ℝ) * (log⁺ (w s) + log⁺ (w y)) := by
    rw [NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, log⁺ (v (s * y)) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro v
      rw [← hz, Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _),
        ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one L _ z
    rw [hfin, add_zero]
    gcongr with w
    rw [map_mul]
    exact Real.posLog_mul
  have h3 : ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w y) ≤ logHeight₁ y := by
    rw [NumberField.logHeight₁_eq]
    have : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v y) := finsum_nonneg fun _ => Real.posLog_nonneg
    linarith
  have h4 : ∑ w : InfinitePlace L, (w.mult : ℝ) * (log⁺ (w s) + log⁺ (w y)) =
      ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w s) +
        ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  linarith

private lemma log_height_one_pair (x : L) : logHeight ![(1 : L), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight]
  unfold logHeight
  rw [mulHeight_swap]

private lemma real_parameter_bound_1 {n d T S D Y A H y : ℝ} (hn1 : 1 ≤ n) (hnd : n ≤ d) (adj_101 : 0 ≤ T)
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hY : Y ≤ n + S + T + n * (n + 2) + n * D) (hy : y ≤ T)
    (hA : A ≤ n * Y) (hH : H ≤ A + 2 * y) :
    H ≤ 3 * (d + 2) ^ 2 * (T + D + n * (S + 1)) := by
  set C : ℝ := 3 * (d + 2) ^ 2 with hC
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := by linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := by linarith
  have h_mem_1968 : d + 2 ≤ C := by rw [hC]; nlinarith
  have h_loc_3918 : d * d ≤ C := by rw [hC]; nlinarith
  have h_loc_4856 : d + d * (d + 2) ≤ C := by rw [hC]; nlinarith
  have h_le_3137 : n * n ≤ d * d := mul_le_mul hnd hnd form_nonneg_of_mem has_matrix_derivative_at_ratio
  have h_le_1184 : n + n * (n + 2) ≤ d + d * (d + 2) :=
    add_le_add hnd (mul_le_mul hnd (by linarith) (by linarith) has_matrix_derivative_at_ratio)
  have h1 : n * T + 2 * T ≤ C * T := by
    have := mul_le_mul_of_nonneg_right (show n + 2 ≤ C by linarith) adj_101
    linarith [show (n + 2) * T = n * T + 2 * T by ring]
  have h2 : n * n * D ≤ C * D := mul_le_mul_of_nonneg_right (by linarith) hD
  have integral_finset : 1 ≤ C := by linarith
  have h3 : n * S ≤ C * (n * S) := le_mul_of_one_le_left (by positivity) integral_finset
  have h4 : n * (n + n * (n + 2)) ≤ C * n := by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (by linarith) form_nonneg_of_mem
  have exists_square_parameter_configuration : n * Y ≤ n * (n + S + T + n * (n + 2) + n * D) := mul_le_mul_of_nonneg_left hY form_nonneg_of_mem
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : n * (n + S + T + n * (n + 2) + n * D) =
      n * (n + n * (n + 2)) + n * S + n * T + n * n * D := by ring
  have hgoal : C * (T + D + n * (S + 1)) = C * T + C * D + C * (n * S) + C * n := by ring
  rw [hgoal]
  linarith

private def number_field_cutoff (N : ℕ) : ℕ := 3 * ((N + 2) * (N + 2))

private lemma computable_ideal_bound_2 : Computable number_field_cutoff := by
  have h : Primrec fun N : ℕ => N + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_mul.comp h h)).to_comp

private lemma ideal_bound_spec : nat_endofunction_condition number_field_cutoff := by
  intro d' d ι _ hd' _ L _ _ hd t ht S
  classical
  set n := finrank ℚ L with hn
  have hn1 : 1 ≤ n := Module.finrank_pos
  set Q : ℕ := ∏ q ∈ S, (q : ℕ) with hQ
  have h_ne_zero_368 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => q.2.ne_zero
  have hlo_136 : Ideal.span {(Q : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast h_ne_zero_368
  set W := (Ideal.finite_factors hlo_136).toFinset with hW
  have h_iff_27 : ∀ w, w ∈ W ↔ (Q : 𝓞 L) ∈ w.asIdeal := fun w => by
    rw [hW, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  choose m hm0 h_le_3312 h_arg_3900 using fun a => exists_nat_le_mulHeight₁ (t a)
  set N : ℕ := ∏ a, m a with hN
  have lie_103 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hm0 a
  have h_loc_17631 : ∀ a, IsIntegral ℤ ((N : L) * t a) := fun a => by
    rw [hN, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Nat.cast_mul,
      mul_comm ((m a : ℕ) : L), mul_assoc]
    have hc : IsIntegral ℤ (((∏ b ∈ Finset.univ.erase a, m b : ℕ)) : L) := by
      rw [← map_natCast (algebraMap ℤ L)]
      exact isIntegral_algebraMap
    exact hc.mul (h_arg_3900 a)
  set complex_linear_combination_1 : ι → 𝓞 L := fun a => ⟨(N : L) * t a, h_loc_17631 a⟩ with h_le_7404
  have h_loc_19620 : ∀ a, ((Q * N : ℕ) : L) * t a = algebraMap (𝓞 L) L ((Q : 𝓞 L) * complex_linear_combination_1 a) := by
    intro a
    rw [map_mul, map_natCast]
    push_cast
    rw [mul_assoc]
    rfl
  have hM1 : ∀ a, ((Q * N : ℕ) : L) * t a ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := fun a => by
    rw [h_loc_19620]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩
  have h_loc_5772 : ∀ w ∈ W, ∀ a, ((Q * N : ℕ) : L) * t a ∈
      (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L) := fun w hw a => by
    rw [h_loc_19620, algebra_map_mem_fractional_ideal]
    exact Ideal.mul_mem_right _ _ ((h_iff_27 w).mp hw)
  obtain ⟨θ, hθ, h_loc_11197⟩ := exists_small_integral_primitive_element (L := L)
  obtain ⟨s₀, hs₀, h_arg_14625⟩ := exists_simultaneous_primitive_multiplier t ht W
  obtain ⟨s, hs0, hs1, h_ne_zero_245, hsize⟩ := integral_scaling_avoid_primes t W s₀ hs₀ h_arg_14625 (Q * N)
    (Nat.pos_of_ne_zero (mul_ne_zero h_ne_zero_368 lie_103)) hM1 h_loc_5772 θ hθ
  refine ⟨s, hs0, fun a => ?_, fun q hq w hw => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp (hs1 a)
    rw [← hz]
    exact z.isIntegral_coe
  · have h_mem_1677 : (Q : 𝓞 L) ∈ w.asIdeal := by
      rw [hQ, Nat.cast_prod]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : Nat.Primes => ((q : ℕ) : 𝓞 L)) hq
      rw [hc]
      exact Ideal.mul_mem_right _ _ hw
    obtain ⟨a, ha⟩ := h_ne_zero_245 w ((h_iff_27 w).mpr h_mem_1677)
    refine ⟨a, ?_⟩
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp (hs1 a)
    rw [← hz, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hzw
    exact ha (by rw [← hz]; exact algebra_map_mem_fractional_ideal.mpr hzw)
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp ht
    have hH := log_height_le_infinite_sum_add s hb (hs1 b)
    set T := ∑ a, logHeight ![(1 : L), t a] with h_arg_14208
    have hT : T = ∑ a, logHeight₁ (t a) := by simp only [h_arg_14208, log_height_one_pair]
    have hnn : ∀ x : L, 0 ≤ logHeight₁ x := fun x => by
      rw [← log_height_one_pair]
      exact logHeight_nonneg _
    have adj_101 : 0 ≤ T := by
      rw [hT]
      exact Finset.sum_nonneg fun a _ => hnn _
    have denominator_mul_height_le_prod : logHeight₁ (t b) ≤ T := by
      rw [hT]
      exact Finset.single_le_sum (fun a _ => hnn _) (Finset.mem_univ b)
    have h_le_5243 : Real.log N ≤ T := by
      rw [hT, hN, Nat.cast_prod, Real.log_prod (fun a _ => by exact_mod_cast hm0 a)]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [logHeight₁_eq_log_mulHeight₁]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (hm0 a)) (h_le_3312 a)
    set distinguished_measure_vector := ∑ q ∈ S, Real.log ((q : ℕ) : ℝ) with h_loc_5342
    have h_loc_2990 : Real.log Q = distinguished_measure_vector := by
      rw [hQ, Nat.cast_prod, Real.log_prod (fun q _ => by exact_mod_cast q.2.ne_zero)]
    have h_le_4051 : 0 ≤ distinguished_measure_vector :=
      Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    set D := |(discr L : ℝ)| with hD
    have hD1 : 1 ≤ D := by
      rw [hD, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero L)
    have h_le_6487 : 0 ≤ Real.log D := Real.log_nonneg hD1
    set B₁ : ℝ := 2 ^ (n + 2) * D with hB₁
    have h_le_5230 : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h_loc_7919 : (1 : ℝ) ≤ ((Q * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero h_ne_zero_368 lie_103)
    set Y : ℝ := n * ((Q * N : ℕ) : ℝ) * B₁ ^ n with hY
    have h_le_6454 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hnR h_loc_7919)
      (one_le_pow₀ h_le_5230)
    have hws : ∀ w : InfinitePlace L, log⁺ (w s) ≤ Real.log Y := fun w => by
      have h1 : w s ≤ Y := (hsize w).trans (by
        rw [hY]
        gcongr
        exact max_le h_le_5230 (h_loc_11197 w))
      calc log⁺ (w s) ≤ log⁺ Y := Real.posLog_le_posLog (by linarith [apply_nonneg w s]) h1
        _ = Real.log Y := Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact h_le_6454)
    have h_loc_1904 : ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w s) ≤ n * Real.log Y := by
      calc ∑ w : InfinitePlace L, (w.mult : ℝ) * log⁺ (w s)
          ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log Y :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hws w) (Nat.cast_nonneg _)
        _ = n * Real.log Y := by
            rw [← Finset.sum_mul, hn]
            congr 1
            exact_mod_cast InfinitePlace.sum_mult_eq
    have h_loc_3706 : Real.log Y =
        Real.log n + distinguished_measure_vector + Real.log N + n * ((n + 2) * Real.log 2 + Real.log D) := by
      rw [hY, hB₁, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity)
        (by positivity), Real.log_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast h_ne_zero_368)
        (by exact_mod_cast lie_103), h_loc_2990]
      push_cast
      ring
    have h_le_4945 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h_loc_5194 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h2n : (n : ℝ) * ((n + 2) * Real.log 2) ≤ n * (n + 2) := by
      have := mul_le_mul_of_nonneg_left h_loc_5194 (by positivity : (0 : ℝ) ≤ n * (n + 2))
      nlinarith
    have h_le_5610 : Real.log Y ≤ n + distinguished_measure_vector + T + n * (n + 2) + n * Real.log D := by
      rw [h_loc_3706]
      nlinarith
    have hF : ((number_field_cutoff d' : ℕ) : ℝ) = 3 * ((d' : ℝ) + 2) ^ 2 := by
      rw [number_field_cutoff]
      push_cast
      ring
    rw [log_height_one_pair, hF]
    exact real_parameter_bound_1 hnR (by exact_mod_cast hd.trans hd') adj_101 h_le_4051 h_le_6487 h_le_5610 denominator_mul_height_le_prod h_loc_1904 hH

theorem computable_ideal_bound : computable_primitive_scaling_at_primes :=
  ⟨number_field_cutoff, computable_ideal_bound_2, ideal_bound_spec⟩

end w_arith.AbelianHeights_1
