module
public import P.EquivariantVectorCovectorFamily_M40813
public import P.EventuallyAndOfFieldExtensions_M20383
public import P.FractionalIdealNormAntitone_M66309

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1

open NumberField IsDedekindDomain Module Height

namespace dedekind_ideal_estimate

section DifferentialExactness

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem regular_on_zero (O : Set K) : RegularOn_1 L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem regular_on_add {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn_1 L O ω₁)
    (h₂ : RegularOn_1 L O ω₂) : RegularOn_1 L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem regular_on_smul {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn_1 L O ω) : RegularOn_1 L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem regular_on_smul_1 {R : Type} [CommRing R] [Algebra R L] {ω : ⋀[K]^g Ω[K⁄L]} {c : L} :
    c ∈ smoothMultipliers_1 L R ω ↔ ∀ O, IsSmoothPlace_1 L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      RegularOn_1 L O (algebraMap L K c • ω) :=
  Iff.rfl

end DifferentialExactness

variable (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}

def differential_lattice (ω : ⋀[K']^g Ω[K'⁄L']) : Submodule (𝓞 L') L' where
  carrier := smoothMultipliers_1 L' (𝓞 L') ω
  zero_mem' := regular_on_smul_1.mpr fun O _ _ => by
    rw [map_zero, zero_smul]
    exact regular_on_zero _
  add_mem' := fun {c₁ c₂} h₁ h₂ => regular_on_smul_1.mpr fun O hO hR => by
    rw [map_add, add_smul]
    exact regular_on_add (regular_on_smul_1.mp h₁ O hO hR) (regular_on_smul_1.mp h₂ O hO hR)
  smul_mem' := fun r {c} h => regular_on_smul_1.mpr fun O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact regular_on_smul (fun x hx y hy => O.mul_mem hx hy) (hR r) (regular_on_smul_1.mp h O hO hR)

end dedekind_ideal_estimate

open dedekind_ideal_estimate in
public theorem dedekind_ideal_estimate_holds : dedekind_ideal_estimate := by
  intro g L K ι _ _ _ _ _ m y a N b hy ha hN hb _ h_loc_2456 h_loc_13322 h_loc_1904
  classical
  obtain ⟨n, hn, y', hy'⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∃ y' : ι → 𝓞 L, ∀ i, (y' i : L) = n * y i := by
    have halg : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
      (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ (y i))
    have hint : ∀ i, IsIntegral ℤ ((∏ j, Algebra.natDenominator (y j)) • y i) := fun i =>
      Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact ⟨_, Finset.prod_ne_zero_iff.mpr fun i _ => (halg i).natDenominator_ne_zero,
      fun i => ⟨_, hint i⟩, fun i => nsmul_eq_mul _ _⟩
  have four_mul_sq_le_size : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h_loc_4797 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_ne_zero_1007 : y' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine Function.ne_iff.mpr ⟨i, fun h => hi ?_⟩
    have h' : (n : L) * y i = 0 := by
      rw [← hy' i, h]
      simp
    exact (mul_eq_zero.mp h').resolve_left four_mul_sq_le_size
  have hx0 : a * n ^ 2 * N ≠ 0 := mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ four_mul_sq_le_size)) h_loc_4797
  set D : ℕ := finrank ℚ L with hD
  have hlt_101 : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : ∀ t : ℝ, ∑ _s : L →+* ℂ, t = D * t := fun t => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have hH : logHeight (fun i => (y' i : L)) = logHeight y := by
    rw [show (fun i => (y' i : L)) = (n : L) • y from funext fun i => by simp [hy' i],
      logHeight_smul_eq_logHeight y four_mul_sq_le_size]
  have hnorm : ∀ (s : L →+* ℂ) (z : L), ‖s (n * z)‖ = n * ‖s z‖ := fun s z => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have hA : ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y' i : L)‖) =
      D * Real.log n + ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) := by
    rw [← hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hy', hnorm]
    rw [← Real.mul_iSup_of_nonneg (Nat.cast_nonneg n), Real.log_mul (Nat.cast_ne_zero.mpr hn)
      (zero_lt_sup_embedding_norm hy s).ne']
  have h_lt_1192 : Real.log |((Algebra.norm ℚ (a * n ^ 2 * N) : ℚ) : ℝ)| =
      ∑ s : L →+* ℂ, Real.log ‖s a‖ + 2 * D * Real.log n + D * Real.log N := by
    rw [log_abs_norm_eq_sum_embeddings hx0]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have e : ∀ s : L →+* ℂ, Real.log ‖s (a * n ^ 2 * N)‖ = Real.log ‖s a‖ + 2 * Real.log n + Real.log N := fun s => by
      have hsa : ‖s a‖ ≠ 0 := (norm_pos_iff.mpr ((map_ne_zero s).mpr ha)).ne'
      rw [map_mul, map_mul, map_pow, map_natCast, map_natCast, norm_mul, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast, Real.log_mul (mul_ne_zero hsa (pow_ne_zero _ hn'.ne')) hN'.ne',
        Real.log_mul hsa (pow_ne_zero _ hn'.ne'), Real.log_pow]
      push_cast
      ring
    simp only [e, Finset.sum_add_distrib, hcard]
    ring
  have hlo_136 := log_span_norm_eq_sum_sub_height h_ne_zero_1007
  have h_loc_22083 : ∑ s : L →+* ℂ, Real.log ‖s a‖ - 2 * ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) + D * Real.log b ≤
      ∑ s : L →+* ℂ, Real.log (m.archimedean_contribution s).toReal / 2 := by
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h_loc_1904 s
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard] at this
    exact this
  obtain ⟨L₁, _, _, a₀, hPQ⟩ := Eventually_1.eve_100 h_loc_2456 h_loc_13322
  refine ⟨L₁, inferInstance, inferInstance, a₀, fun L' K' _ _ _ _ _ b₀ hc => ?_⟩
  obtain ⟨⟨c₀, hc₀, h_le_5846⟩, hS⟩ := hPQ L' K' b₀ hc
  letI : Algebra L L' := (b₀.comp a₀).toAlgebra
  have hj : algebraMap L L' = b₀.comp a₀ := rfl
  have h_loc_2985 : (algebraMap L' K').comp (b₀.comp a₀) = (algebraMap K K').comp (algebraMap L K) := hc.1.symm
  have first_period_eq : differential_lattice L' K' (m.base_change_volume_form L' K') ≠ ⊥ := fun h =>
    h_le_5846 ((Submodule.eq_bot_iff _).mp h c₀ hc₀)
  have hM : ∀ c ∈ differential_lattice L' K' (m.base_change_volume_form L' K'), ∀ w : HeightOneSpectrum (𝓞 L'), ∃ i,
      w.valuation L' (c * algebraMap L L' (a * n ^ 2 * N)) ≤ w.valuation L' (algebraMap L L' (y' i)) ^ 2 := by
    intro c hc w
    obtain ⟨i, hi⟩ := hS c hc (b₀.comp a₀) h_loc_2985 w
    refine ⟨i, ?_⟩
    have e₁ : c * algebraMap L L' (a * n ^ 2 * N) = c * (b₀.comp a₀) (a * N) * algebraMap L L' n ^ 2 := by
      rw [hj]
      simp only [map_mul, map_pow]
      ring
    have e₂ : algebraMap L L' (y' i) = (b₀.comp a₀) (y i) * algebraMap L L' n := by
      rw [hy' i, map_mul, mul_comm, hj]
    rw [e₁, e₂, map_mul (w.valuation L') (c * _), map_mul (w.valuation L') ((b₀.comp a₀) (y i)), mul_pow,
      map_pow]
    gcongr
  obtain ⟨I, hI0, hIM, h_le_4670⟩ := exists_coordinate_valuation_bound_1 h_ne_zero_1007 hx0 _ first_period_eq hM
  refine ⟨I, hI0, congrArg (fun S : Submodule (𝓞 L') L' => (S : Set L')) hIM, ?_⟩
  have hfin : (finrank ℚ L' : ℝ) = D * finrank L L' := by
    rw [hD, ← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  have hme_113 : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  set A := ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖)
  set valuative_approximation := ∑ s : L →+* ℂ, Real.log ‖s a‖
  have hX : (2 * A - 2 * logHeight y - valuative_approximation - D * Real.log N) / D ≤
      Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' := by
    rw [hfin, div_le_div_iff₀ hlt_101 (mul_pos hlt_101 hme_113)]
    rw [hlo_136, hA, hH, h_lt_1192] at h_le_4670
    nlinarith
  have hY : (valuative_approximation - 2 * A + D * Real.log b) / D ≤ (∑ s : L →+* ℂ, Real.log (m.archimedean_contribution s).toReal / 2) / D :=
    div_le_div_of_nonneg_right h_loc_22083 hlt_101.le
  have key : (2 * A - 2 * logHeight y - valuative_approximation - D * Real.log N) / D + (valuative_approximation - 2 * A + D * Real.log b) / D =
      -(2 * logHeight y / D + Real.log N - Real.log b) := by
    field_simp
    ring
  linarith

end w_arith.AbelianHeights_1.Neron_1
