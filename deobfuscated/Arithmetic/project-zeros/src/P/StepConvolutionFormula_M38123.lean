module
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.IndependentSumMatrixEstimate_M99878

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixVolume

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

section Mri_100

variable {L : Type*} [CompleteValuedLattice L]

theorem step_convolution_ceil (x y : Mri_100 L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) :
    (⨆ a, x.step a ⊓ y.step (c - a)) = ⨆ a, x.step a ⊓ y.step ((⌈c⌉ : ℤ) - a) := by
  apply le_antisymm
  · refine iSup_le fun a => le_iSup_of_le ((⌈a⌉ : ℤ) : ℝ) ?_
    rw [hx a]
    refine inf_le_inf_left _ ?_
    have h1 : y.step (c - a) ≤ y.step (c - (⌈a⌉ : ℤ)) := y.anti (by linarith [Int.le_ceil a])
    have h2 : y.step (c - (⌈a⌉ : ℤ)) = y.step ((⌈c⌉ : ℤ) - (⌈a⌉ : ℤ)) := by
      rw [hy (c - (⌈a⌉ : ℤ)), Int.ceil_sub_intCast]
      push_cast
      rfl
    exact h1.trans h2.le
  · exact iSup_le fun a => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [Int.le_ceil c])))

theorem step_convolution_formula (x y : Mri_100 L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) : (x ⊞₂ y).step c = (x ⊞₂ y).step (⌈c⌉ : ℤ) := by
  apply le_antisymm
  · rw [Mri_100.sum_step_eq_finset_sup x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c'' combined_constant_le => ?_
    rcases lt_or_ge c'' c with h | h
    · rw [Mri_100.sum_step_eq_finset_sup]
      exact iInf₂_le c'' h
    · have hc1 : ((⌈c⌉ : ℤ) : ℝ) < c + 1 := Int.ceil_lt_add_one c
      have combined_constant_le : (c'' : ℝ) < (⌈c⌉ : ℤ) := combined_constant_le
      set c' : ℝ := (c + (((⌈c⌉ : ℤ) : ℝ) - 1)) / 2 with h_arg_2002
      have h_lt_795 : c' < c := by rw [h_arg_2002]; linarith
      have e1 : ⌈c'⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        constructor
        · rw [h_arg_2002]; linarith
        · rw [h_arg_2002]; linarith [Int.le_ceil c]
      have e2 : ⌈c''⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        exact ⟨by linarith, combined_constant_le.le⟩
      have f1 := step_convolution_ceil x y hx hy c''
      have f2 := step_convolution_ceil x y hx hy c'
      rw [e2] at f1
      rw [e1] at f2
      rw [f1, ← f2, Mri_100.sum_step_eq_finset_sup]
      exact iInf₂_le c' h_lt_795
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end Mri_100

variable {K : Type} [Field K] {M : Fin_101 K}

theorem bounded_integral_filtration_add {x y : M.F} {R R' : ℕ} (hx : weighted_atlas_transform.is_bounded_integral_filtration x R) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R') :
    weighted_atlas_transform.is_bounded_integral_filtration (x ⊞₂ y) (R + R') := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, h_loc_18248⟩ := hy
  refine ⟨step_convolution_formula x y hx1 hy1, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [Mri_100.sum_step_eq_finset_sup]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(R : ℝ)) ?_
    have combined_constant_le : c' < -((R + R' : ℕ) : ℝ) := hc'
    push_cast at combined_constant_le
    rw [hx2]
    refine le_inf le_rfl ?_
    rw [← hy2]
    exact y.anti (by linarith)
  · apply le_antisymm _ bot_le
    rw [Mri_100.sum_step_eq_finset_sup]
    have hlt : ((R + R' : ℕ) : ℝ) + 1 / 2 < ((R + R' : ℕ) : ℝ) + 1 := by linarith
    have hmem : ((R + R' : ℕ) : ℝ) + 1 / 2 ∈ Set.Iio (((R + R' : ℕ) : ℝ) + 1) := hlt
    refine (iInf₂_le _ hmem).trans ?_
    refine iSup_le fun a => ?_
    push_cast
    rcases le_or_gt a R with ha | ha
    · refine inf_le_right.trans ?_
      rw [hy1]
      have h_loc_12698 : (R' : ℤ) < ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := by
        rw [Int.lt_ceil]
        push_cast
        linarith
      rw [← h_loc_18248]
      refine y.anti ?_
      have : ((R' : ℤ) + 1 : ℤ) ≤ ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := h_loc_12698
      exact_mod_cast this
    · refine inf_le_left.trans ?_
      rw [hx1]
      have h_loc_12698 : (R : ℤ) < ⌈a⌉ := by
        rw [Int.lt_ceil]
        exact_mod_cast ha
      rw [← hx3]
      refine x.anti ?_
      have : ((R : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := h_loc_12698
      exact_mod_cast this

end ExtendedRiemannHypothesis_1.MatrixVolume
