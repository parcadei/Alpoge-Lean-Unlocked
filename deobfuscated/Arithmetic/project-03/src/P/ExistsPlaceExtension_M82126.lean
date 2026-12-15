module
public import P.DedekindPrimeCondition_M84706

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain

private lemma eventually_finite_place_eq_one_1 {L : Type} [Field L] [NumberField L] {x : L}
    (hx : x ≠ 0) : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, FinitePlace.mk w x = 1 := by
  rw [Filter.eventually_cofinite]
  exact (FinitePlace.hasFiniteMulSupport hx).preimage
    (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)

private lemma eventually_finite_place_eq_one_2 {L ι : Type} [Field L] [NumberField L]
    [Finite ι] (y : ι → L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ c, y c ≠ 0 → FinitePlace.mk w (y c) = 1 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases h : y c = 0
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · exact (eventually_finite_place_eq_one_1 h).mono fun _ hw _ => hw

private lemma log_sup_binary_eq_zero {ι : Type} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) : Real.log (⨆ i, f i) = 0 := by
  by_cases h : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := h
    have : Nonempty ι := ⟨i⟩
    have hsup : ⨆ j, f j = 1 := le_antisymm
      (ciSup_le fun j => by rcases hf j with h | h <;> simp [h])
      (hi ▸ le_ciSup (Set.finite_range f).bddAbove i)
    simp [hsup]
  · push Not at h
    have house_zero_2 : f = fun _ => 0 := funext fun i => (hf i).resolve_right (h i)
    simp [house_zero_2]

private lemma archimedean_contribution_comp_1 {g : ℕ} {K L E E' : Type} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AffineFunctionFieldModel K E g)
    (m' : AffineFunctionFieldModel L E' g) (hm : m.Regular_1)
    (h_loc_1904 : ∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L))) :
    m'.Regular_1 := fun s => by
  rw [h_loc_1904]
  exact hm _

private lemma exists_place_extension {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, h_mem_1677⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun hbot => w.ne_bot ?_⟩, h_mem_1677⟩
  rw [← h_mem_1677, hbot]
  simp [← RingHom.ker_eq_comap_bot]

private lemma local_degree_strict_bound {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    (0 : ℝ) < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := w'.isPrime
  exact_mod_cast Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

private lemma ereal_pos_mul_neg {r : ℝ} (hr : 0 < r) {x : EReal} (hx : x < 0) :
    (r : EReal) * x < 0 :=
  EReal.mul_neg_iff.2 (Or.inl ⟨EReal.coe_pos.2 hr, hx⟩)

theorem dedekind_arithmetic_criterion : ideal_norm_condition_12 := by
  intro h_le_2504 h_loc_18719 hBC h_loc_14065 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := h_le_2504 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨N, N₁, hN, h_loc_22160, hloc⟩ := h₁ M hM ((dvd_mul_right _ _).trans hdvd)
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, szp_100⟩ := h_loc_22160 τ hτ L i y hy hζ h_loc_20176
  have hclosed : ∀ k : evaluation_field hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (evaluation_field hM ρ)) :=
    h₂ M hM ((dvd_mul_left _ _).trans hdvd) τ hτ L i y hy h_loc_20176 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_7006, h_loc_1959, hcomp⟩ :=
    h_loc_18719 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_loc_20176 hclosed
  obtain ⟨m', h_loc_18213, hcoeff, h_loc_1904⟩ := hBC g L L₁ _ _ φ hcomp m
  have hm' : m'.Regular_1 := archimedean_contribution_comp_1 m m' hm h_loc_1904
  have hy₁ : embedded_coordinate_condition i₁ (theta_value_at_level M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, ha, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_loc_1959 F₁ ρ₁ h_le_7006 (szp_100 F₁ ρ₁ h_le_7006) m' hm'
  have lie_103 : (N : L₁) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_loc_11972 : ∀ᶠ w' in Filter.cofinite, 0 ≤ m'.local_height_contribution w' := by
    filter_upwards [eventually_finite_place_eq_one_1 ha, eventually_finite_place_eq_one_1 lie_103,
      eventually_finite_place_eq_one_2 (algebraMap L L₁ ∘ y)] with w' hwa h_le_5601 hwy
    have hsup : Real.log (⨆ c, FinitePlace.mk w' ((algebraMap L L₁ ∘ y) c)) = 0 := by
      refine log_sup_binary_eq_zero _ fun c => ?_
      by_cases hc : (algebraMap L L₁ ∘ y) c = 0
      · left
        rw [hc, map_zero]
      · exact Or.inr (hwy c hc)
    have := hbound w'
    rw [hwa, h_le_5601, hsup] at this
    simpa using this
  have hfac := h_loc_14065 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    h_loc_18213 hcoeff
  choose p hp using fun w : HeightOneSpectrum (𝓞 L) => exists_place_extension (L := L₁) w
  have hinj : Function.Injective p := fun w v h =>
    HeightOneSpectrum.ext (by rw [← hp w, ← hp v, h])
  rw [Filter.eventually_cofinite] at h_loc_11972 ⊢
  refine (h_loc_11972.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le] at hw ⊢
  rw [hfac w (p w) (hp w)]
  exact ereal_pos_mul_neg (local_degree_strict_bound (p w)) hw

end w_arith.AbelianHeights_1
