module
public import P.LevelCharacteristicCondition_M45737

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

private theorem exists_localization_coprime_fraction {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R)
    [p.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime p)] (s' t' : R) (ht' : t' ≠ 0) :
    ∃ s t : R, t ≠ 0 ∧ s * t' = t * s' ∧
      IsRelPrime (algebraMap R (Localization.AtPrime p) s)
        (algebraMap R (Localization.AtPrime p) t) := by
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.injective (S := Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hy : algebraMap R (Localization.AtPrime p) t' ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap R (Localization.AtPrime p))]
    exact hinj.ne ht'
  obtain ⟨t₀, s₀, d, hrel, hdt, hds⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hy
      (algebraMap R (Localization.AtPrime p) s')
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj p.primeCompl s₀
  obtain ⟨⟨c, v⟩, wed_100⟩ := IsLocalization.surj p.primeCompl t₀
  dsimp only at hu wed_100
  have hw : IsUnit (algebraMap R (Localization.AtPrime p) u *
      algebraMap R (Localization.AtPrime p) v) :=
    (IsLocalization.map_units (Localization.AtPrime p) u).mul
      (IsLocalization.map_units (Localization.AtPrime p) v)
  have hs : algebraMap R (Localization.AtPrime p) (a * v) =
      s₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← hu]
    ring
  have ht : algebraMap R (Localization.AtPrime p) (c * u) =
      t₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← wed_100]
    ring
  refine ⟨a * v, c * u, ?_, ?_, ?_⟩
  · intro h0
    apply hy
    rw [← hdt]
    have h1 : t₀ * (algebraMap R (Localization.AtPrime p) u *
        algebraMap R (Localization.AtPrime p) v) = 0 := by
      rw [← ht, h0, map_zero]
    rw [hw.mul_left_eq_zero] at h1
    rw [h1, mul_zero]
  · apply hinj
    simp only [map_mul]
    rw [← hu, ← wed_100, ← hdt, ← hds]
    ring
  · rw [hs, ht]
    exact (isRelPrime_mul_unit_right hw).mpr hrel.symm

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F]

private theorem standard_coordinate_ne_zero_1 {hM : 0 < M}
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {b : Der_100 g M}
    (hb : evaluation_coordinate hM ρ b ≠ 0) : ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
  intro h0
  apply hb
  apply Subtype.ext
  show ρ (X b) / ρ (X (standard_derivation_conditions hM)) = 0
  rw [h0, div_zero]

private theorem evaluation_standard_coordinate_eq_one {hM : 0 < M}
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {b : Der_100 g M}
    (hb : evaluation_coordinate hM ρ b ≠ 0) : evaluation_coordinate hM ρ (standard_derivation_conditions hM) = 1 := by
  apply Subtype.ext
  show ρ (X (standard_derivation_conditions hM)) / ρ (X (standard_derivation_conditions hM)) = 1
  exact div_self (standard_coordinate_ne_zero_1 hb)

private theorem evaluation_field_coordinate_ratios (hM : 0 < M)
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) :
    evaluation_field hM ρ = IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (standard_derivation_conditions hM))) :=
  rfl

private theorem exists_fraction_affine_chart {hM : 0 < M}
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {b : Der_100 g M}
    (hb : evaluation_coordinate hM ρ b ≠ 0) (r : evaluation_field hM ρ) :
    ∃ s t : affine_chart_to_sections hM ρ b, t ≠ 0 ∧ r * t = s := by
  have h_ne_zero_1249 := evaluation_standard_coordinate_eq_one hb
  obtain ⟨x, hx⟩ := r
  have hK := evaluation_field_coordinate_ratios hM ρ
  have hx' : x ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (standard_derivation_conditions hM))) := hK ▸ hx
  suffices h : ∀ (y : F) (hy : y ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (standard_derivation_conditions hM)))), ∃ s t : affine_chart_to_sections hM ρ b,
      t ≠ 0 ∧ (⟨y, hK.ge hy⟩ : evaluation_field hM ρ) * t = s from h x hx'
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨⟨evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩,
      ⟨evaluation_coordinate hM ρ (standard_derivation_conditions hM) / evaluation_coordinate hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨standard_derivation_conditions hM, rfl⟩)⟩, ?_, ?_⟩
    · intro h
      have h' : evaluation_coordinate hM ρ (standard_derivation_conditions hM) / evaluation_coordinate hM ρ b = 0 :=
        congrArg Subtype.val h
      rw [h_ne_zero_1249, one_div, inv_eq_zero] at h'
      exact hb h'
    · show evaluation_coordinate hM ρ c *
          (evaluation_coordinate hM ρ (standard_derivation_conditions hM) / evaluation_coordinate hM ρ b) =
        evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b
      rw [h_ne_zero_1249, mul_one_div]
  | algebraMap a =>
    refine ⟨algebraMap L _ a, 1, one_ne_zero, ?_⟩
    rw [OneMemClass.coe_one, mul_one]
    rfl
  | add x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have hsum : (⟨x + y, hK.ge (add_mem hx hy)⟩ : evaluation_field hM ρ) =
        ⟨x, hK.ge hx⟩ + ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [hsum, ← e₁, ← e₂]
    ring
  | inv x hx ih =>
    obtain ⟨s, t, ht, e⟩ := ih
    have hinv : (⟨x⁻¹, hK.ge (inv_mem hx)⟩ : evaluation_field hM ρ) = (⟨x, hK.ge hx⟩)⁻¹ :=
      rfl
    by_cases hX : (⟨x, hK.ge hx⟩ : evaluation_field hM ρ) = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hinv, hX, inv_zero, zero_mul, ZeroMemClass.coe_zero]
    · refine ⟨t, s, ?_, ?_⟩
      · intro hs
        rw [hs, ZeroMemClass.coe_zero] at e
        rcases mul_eq_zero.mp e with h | h
        · exact hX h
        · exact ht (ZeroMemClass.coe_eq_zero.mp h)
      · rw [hinv, ← e, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * s₂, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have height_bound_prod : (⟨x * y, hK.ge (mul_mem hx hy)⟩ : evaluation_field hM ρ) =
        ⟨x, hK.ge hx⟩ * ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul]
    rw [height_bound_prod, ← e₁, ← e₂]
    ring

theorem number_field_analytic_condition_3 : analytic_number_field_hypothesis := by
  intro h g
  obtain ⟨M₀, h_loc_3537, h_arg_10543⟩ := h g
  refine ⟨M₀, h_loc_3537, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ hφ h_loc_17422 h_loc_12994 h_mem_1423 r hr
  obtain ⟨hfac, hcop⟩ := h_arg_10543 M hM hdvd
  have hb : evaluation_coordinate hM ρ b ≠ 0 := by
    intro h0
    have h1 := h_mem_1423 b
    rw [div_self h_loc_12994] at h1
    have h2 : (⟨evaluation_coordinate hM ρ b / evaluation_coordinate hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : affine_chart_to_sections hM ρ b) = 0 :=
      Subtype.ext (show evaluation_coordinate hM ρ b / evaluation_coordinate hM ρ b = 0 by
        rw [h0, div_zero])
    rw [h2, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s', t', ht', e'⟩ := exists_fraction_affine_chart hb r
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have := hfac τ hτ L i y hy F ρ hρ b φ hφ
  obtain ⟨s, t, ht, pairing_bound_of_geometric_decay, hrel⟩ := exists_localization_coprime_fraction (RingHom.ker φ) s' t' ht'
  have backward_orbit_weight_2 : (t : evaluation_field hM ρ) ≠ 0 := fun h0 => ht (ZeroMemClass.coe_eq_zero.mp h0)
  have h_loc_9722 : (t' : evaluation_field hM ρ) ≠ 0 :=
    fun h0 => ht' (ZeroMemClass.coe_eq_zero.mp h0)
  have exists_log_height_bound_of_monic : r * t = s := by
    apply mul_right_cancel₀ h_loc_9722
    have h3 := congrArg (fun a : affine_chart_to_sections hM ρ b => (a : evaluation_field hM ρ)) pairing_bound_of_geometric_decay
    simp only [MulMemClass.coe_mul] at h3
    rw [h3, ← e']
    ring
  refine ⟨s, t, hcop τ hτ L i y hy F ρ hρ b φ hφ z₀ h_loc_17422 h_loc_12994 h_mem_1423 s t ht hrel ?_, exists_log_height_bound_of_monic⟩
  obtain ⟨H, U, hU, hz, hH, hae⟩ := hr
  refine ⟨H, U, hU, hz, hH, ?_⟩
  have hst : (s : evaluation_field hM ρ) / (t : evaluation_field hM ρ) = r := by
    rw [div_eq_iff backward_orbit_weight_2, exists_log_height_bound_of_monic]
  rw [hst]
  exact hae

end w_arith.AbelianHeights_1
