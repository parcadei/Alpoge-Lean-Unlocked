module

public import P.RationalBoxApproximation_M51188
public import P.DetOneFamilyEstimate_M26220
public import P.SumBiUnionLe_M33863

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono fun o ho => h o ho

theorem frame_matrix_apply_add (A B : characteristic_locus → Prop) : thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B := by
  unfold thi_100
  exact measureReal_union_le (μ := IntegralFieldRealization) {o | A o} {o | B o}

theorem uniformization_right {M N : ℕ} [NeZero M] [NeZero N] {E₁ : characteristic_locus → ZMod M} {E₂ : characteristic_locus → ZMod N}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) : siegel_uniformization_1 E₂ :=
  Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right hE

theorem siegel_uniformization_linear_combination {M : ℕ} [NeZero M] {E₁ E₂ : characteristic_locus → ZMod M} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {c₁ : ZMod M} (c₂ : ZMod M)
    (hc : IsUnit c₁) : siegel_uniformization_1 fun o => c₁ * E₁ o + c₂ * E₂ o := by
  let f : ZMod M × ZMod M →+ ZMod M :=
    { toFun := fun p => c₁ * p.1 + c₂ * p.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, hu⟩ := hc
    refine ⟨(↑u⁻¹ * y, 0), ?_⟩
    show c₁ * (↑u⁻¹ * y) + c₂ * 0 = y
    rw [mul_zero, add_zero, ← hu, Units.mul_inv_cancel_left]
  exact hE.comp (prime_condition_of_surjective f hf)

theorem residue_disagreement_union_bound {M : ℕ} [NeZero M] {E₁ E₂ : characteristic_locus → ZMod M} {V₁ V₂ W : characteristic_locus → ℤ} (c₁ c₂ : ℤ) :
    thi_100 (fun o => (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ derivation_residue_set M W o) ≤
      thi_100 (fun o => E₁ o ≠ derivation_residue_set M V₁ o) + thi_100 (fun o => E₂ o ≠ derivation_residue_set M V₂ o) +
        thi_100 (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) := by
  have h1 : ∀ o, (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ derivation_residue_set M W o →
      (E₁ o ≠ derivation_residue_set M V₁ o ∨ E₂ o ≠ derivation_residue_set M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o := by
    intro o h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    apply h
    rw [h₁, h₂]
    simp only [derivation_residue_set, h₃]
    push_cast
    ring
  calc _ ≤ thi_100 (fun o => (E₁ o ≠ derivation_residue_set M V₁ o ∨ E₂ o ≠ derivation_residue_set M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        locus_measure_mono h1
    _ ≤ thi_100 (fun o => E₁ o ≠ derivation_residue_set M V₁ o ∨ E₂ o ≠ derivation_residue_set M V₂ o) + thi_100 (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        frame_matrix_apply_add _ _
    _ ≤ _ := by linarith [frame_matrix_apply_add (fun o => E₁ o ≠ derivation_residue_set M V₁ o) (fun o => E₂ o ≠ derivation_residue_set M V₂ o)]

theorem fresh_integer_coordinate (ω : indexed_polynomial_family_parameter_condition) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (hle_101 : 1 ≤ Hn)
    (h_arg_2908 : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) {a : ℕ} (harnack_imaginary_part : 1 ≤ a) (polynomial_differentiation : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hoff : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) :
    ω.hol_101 (((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / ω.Λ) fun P =>
      (Function.Injective fun v => ((ν v : ℤ) : prime_field_alg_closure P)) ∧ ((a : ℕ) : prime_field_alg_closure P) ≠ 0 ∧
        ∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : prime_field_alg_closure P) ≠ 0 := by
  classical
  set N : Finset ℤ := Finset.univ.image fun v => (a : ℤ) * ν v with hN
  have ha0 : (0 : ℤ) < a := by exact_mod_cast harnack_imaginary_part
  have hinj : Function.Injective fun v => (a : ℤ) * ν v := fun v v' h => hν (mul_left_cancel₀ ha0.ne' h)
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h_mem_925 : (a : ℝ) ≤ 2 := by exact_mod_cast polynomial_differentiation
  have h_loc_6012 : (1 : ℝ) ≤ a := by exact_mod_cast harnack_imaginary_part
  have h_loc_9269 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have h_le_2509 : ∀ x ∈ N, |(x : ℝ)| ≤ 3 * Hn := by
    intro x hx
    rw [hN, Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (h_arg_2908 v).1
    have h2 := (h_arg_2908 v).2
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsN : (a : ℤ) * wi + 1 ∉ N := by
    intro hs
    rw [hN, Finset.mem_image] at hs
    obtain ⟨v, -, wed_100⟩ := hs
    apply hoff v
    linear_combination -wed_100
  have qua_113 : |(((a : ℤ) * wi + 1 : ℤ) : ℝ)| ≤ 3 * Hn := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hM := inj_on_outside_small_exception ω (N := N) (s := (a : ℤ) * wi + 1) (Hn := 3 * Hn) (by linarith) h_le_2509 hsN qua_113
  rw [hcard] at hM
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω hM (by rw [show (2 : ℝ) * (3 * Hn) = 6 * Hn by ring]) ?_
  intro P hP hI
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 := ω.seven_le_mem P hP
  have hc : ∀ x y : ℤ, ((x : prime_field_alg_closure P) = (y : prime_field_alg_closure P)) ↔ ((x : ZMod (P : ℕ)) = (y : ZMod (P : ℕ))) := by
    intro x y
    rw [← map_intCast (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)) x,
      ← map_intCast (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)) y]
    exact (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective.eq_iff
  have hmem : ∀ v, (a : ℤ) * ν v ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    intro v
    rw [Finset.coe_insert]
    exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)))
  have h_mem_2222 : (a : ℤ) * wi + 1 ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_insert]
    exact Set.mem_insert _ _
  refine ⟨fun v v' h => ?_, fun h0 => ?_, fun v h0 => ?_⟩
  · have h1 := (hc _ _).1 h
    apply hinj
    apply hI (hmem v) (hmem v')
    show (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v' : ℤ) : ZMod (P : ℕ))
    push_cast
    rw [h1]
  · have h1 : ((a : ℕ) : ZMod (P : ℕ)) = 0 := by
      apply (algebraMap (ZMod (P : ℕ)) (prime_field_alg_closure P)).injective
      rw [map_natCast, h0, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (ZMod (P : ℕ)) (P : ℕ) a).1 h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  · have h1 := (hc _ 0).1 (by rw [h0]; simp)
    apply hsN
    have h2 := hI h_mem_2222 (hmem v) (by
      show (((a : ℤ) * wi + 1 : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ))
      push_cast at h1 ⊢
      linear_combination h1)
    rw [h2]
    exact Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration
