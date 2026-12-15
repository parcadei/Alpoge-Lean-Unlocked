module
public import P.DedekindPrimeCondition_M84706

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain

variable {g : ℕ}

private lemma archimedean_contribution_comp {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AffineFunctionFieldModel K E g)
    (m' : AffineFunctionFieldModel L E' g) (hm : m.Regular_1)
    (h_loc_1904 : ∀ s : L →+* ℂ, m'.archimedean_contribution s = m.archimedean_contribution (s.comp (algebraMap K L))) :
    m'.Regular_1 := fun s => by
  rw [h_loc_1904]
  exact hm _

private lemma exists_prime_above_1 {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, h_mem_1677⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun h => w.ne_bot ?_⟩, h_mem_1677⟩
  rw [← h_mem_1677, h]
  simp [← RingHom.ker_eq_comap_bot]

private lemma local_degree_strict_bound {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    0 < w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) :=
  Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem dedekind_number_field_condition_24 : dedekind_prime_condition_31 := by
  intro h_le_2504 h_loc_18719 h_arg_12706 h_loc_14065 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := h_le_2504 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_loc_20176 F _ _ ρ hρ m hm w => ?_⟩
  have d₁ : M₁ ∣ M := (dvd_mul_right _ _).trans hdvd
  have d₂ : M₂ ∣ M := (dvd_mul_left _ _).trans hdvd
  obtain ⟨N, N₁, -, h_loc_22160, hloc⟩ := h₁ M hM d₁
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, szp_100⟩ := h_loc_22160 τ hτ L i y hy hζ h_loc_20176
  have hclosed := h₂ M hM d₂ τ hτ L i y hy h_loc_20176 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, h_le_7006, h_loc_1959, hcomp⟩ :=
    h_loc_18719 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ h_loc_20176 hclosed
  obtain ⟨m', h_loc_18213, hcoeff, h_loc_1904⟩ := h_arg_12706 g L L₁ _ _ φ hcomp m
  have hm' := archimedean_contribution_comp m m' hm h_loc_1904
  have hy₁ : embedded_coordinate_condition i₁ (theta_value_at_level M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, -, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ h_loc_1959 F₁ ρ₁ h_le_7006 (szp_100 F₁ ρ₁ h_le_7006) m' hm'
  obtain ⟨w', hw'⟩ := exists_prime_above_1 (L := L₁) w
  have heq := h_loc_14065 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    h_loc_18213 hcoeff w w' hw'
  have hpos : (0 : ℝ) <
      ((w'.asIdeal.ramificationIdx (𝓞 L) * w'.asIdeal.inertiaDeg (𝓞 L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (local_degree_strict_bound w')
  intro hbot
  rw [hbot, EReal.coe_mul_bot_of_pos hpos] at heq
  have hle := hbound w'
  rw [heq, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

end w_arith.AbelianHeights_1
