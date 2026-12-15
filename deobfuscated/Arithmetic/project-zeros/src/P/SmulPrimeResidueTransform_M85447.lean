module

public import P.PrimeResidueTransform_M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeResidueMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem smul_prime_residue_transform (g : residue_coordinate_space) (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : characteristic_locus → ∀ α, ZMod (Q α)) (hA : Loc A) :
    g • prime_residue_transform (w := w) P ρ₀ A = prime_residue_transform (w := w) P ρ₀ (prime_power_lift_condition_reindex g A) := by
  unfold prime_residue_transform
  rw [smul_box_add, smul_finset_sum_character_1, smul_comm, smul_local_observable g hA]
  congr 2
  funext i
  rw [smul_local_observable g (Z := fun o => restrict_residue_prefix i (A o)) (hA.comp (restrict_residue_prefix i))]
  rfl

theorem norm_smul_of_fixes_zero {X : Type} [MetricSpace X] [MetricCone X] [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X] (g : residue_coordinate_space)
    (x : X) (h0 : g • (0 : X) = 0) : isi_100 (g • x) = isi_100 x := by
  have h := dist_smul g x 0
  rw [h0] at h
  simpa [isi_100] using h

theorem independent_residue_observables (P : Nat.Primes) (ρ₀ : ℝ≥0) (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A₁ A₂ : characteristic_locus → ∀ α, ZMod (Q α))
    (h₁ : siegel_uniformization_1 (exi_114 X A₁)) (h₂ : siegel_uniformization_1 (exi_114 X A₂)) {I I₁ : Finset prime_measure_index} (hd : Disjoint I I₁)
    (hI : DependsOn (exi_114 X A₁) (I : Set prime_measure_index)) (hI₁ : DependsOn A₂ (I₁ : Set prime_measure_index)) :
    dist (prime_residue_transform (w := w) P ρ₀ A₁) (prime_residue_transform (w := w) P ρ₀ A₂) ≤
      Real.sqrt 2 * isi_100 (prime_residue_transform (w := w) P ρ₀ A₁) := by
  have hA₁ : siegel_uniformization_1 A₁ := siegel_uniformization_1.snd h₁
  have hA₂ : siegel_uniformization_1 A₂ := siegel_uniformization_1.snd h₂
  have hL₁ : Loc A₁ := hA₁.1
  obtain ⟨g, hg⟩ := siegel_uniformization_1.conj hA₁ hA₂
  set y₁ := prime_residue_transform (w := w) P ρ₀ A₁ with hy₁
  set y₂ := prime_residue_transform (w := w) P ρ₀ A₂ with hy₂
  have hgy : g • y₁ = y₂ := by rw [hy₁, smul_prime_residue_transform g P ρ₀ A₁ hL₁, hg]
  have hn : isi_100 y₂ = isi_100 y₁ := by rw [← hgy]; exact norm_smul_of_fixes_zero g y₁ (pri_109 g)
  have hfix : bou_100 A₁ y₁ := fun g' hg' => by rw [hy₁, smul_prime_residue_transform g' P ρ₀ A₁ hL₁, hg']
  have hind : Indep (exi_114 X A₁) A₂ := indep_of_disjoint_supports hI hI₁ hd
  have hsnd : observable_relation A₁ (exi_114 X A₁) := fun _ _ h => congrArg Prod.snd h
  have height_bihomogeneous_le : ∀ i, matrix_family_bilinear_form y₁ (witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A₂ o)) = 0 := fun i =>
    (bilinear_pair_of_indep (hind.mono hsnd (fun _ _ h => congrArg (restrict_residue_prefix i) h)) hfix).2
  have hlast : matrix_family_bilinear_form y₁ (witt_lift_matrix_condition (w.core P).W' A₂) = 0 := (bilinear_pair_of_indep (hind.mono hsnd (fun _ _ h => h)) hfix).2
  have hip : 0 ≤ matrix_family_bilinear_form y₁ y₂ := by
    have e1 := pairing_box_add_of_opposite y₁ (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A₂ o))
      (ρ₀ • witt_lift_matrix_condition (w.core P).W' A₂)
    have e2 := Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le y₁ (Finset.range r) fun i => witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A₂ o)
    have spe_100 : matrix_family_bilinear_form y₁ (ρ₀ • witt_lift_matrix_condition (w.core P).W' A₂) = 0 := by
      have := bilinear_form_smul_invariant 1 ρ₀ y₁ (witt_lift_matrix_condition (w.core P).W' A₂)
      rw [one_smul, hlast] at this
      simpa using this
    have finite_prime_condition_of_max_valuation_diff : ∑ i ∈ Finset.range r, matrix_family_bilinear_form y₁ (witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A₂ o)) = 0 :=
      Finset.sum_eq_zero fun i _ => height_bihomogeneous_le i
    have integral_polynomial_hypothesis_of_aux_conditions : y₂ = (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A₂ o)) ⊞₂
      ρ₀ • witt_lift_matrix_condition (w.core P).W' A₂ := rfl
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    linarith
  have has_deriv_at_linear_mul_difference := dist_sq_eq_symm_integral y₁ y₂
  have hsq : dist y₁ y₂ ^ 2 ≤ (Real.sqrt 2 * isi_100 y₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), has_deriv_at_linear_mul_difference, hn]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (matrix_norm_nonneg _))).2

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeResidueMeasure_2
