module

public import P.HermitianPairingEqTwiceNormSq_M81139

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

def matrix_polynomial_weight (κ : ℝ) (b local_pair_relation : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b⌋

theorem polynomial_matrix_weight_nonneg (κ : ℝ) (b local_pair_relation : ℕ) (θ x : ℝ) : 0 ≤ matrix_polynomial_weight κ b local_pair_relation θ x := by
  unfold matrix_polynomial_weight
  have wed_100 : 0 ≤ min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) := le_min (le_max_right _ _) (by positivity)
  have hf : (0 : ℤ) ≤ ⌊min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b⌋ :=
    Int.floor_nonneg.2 (div_nonneg wed_100 (Nat.cast_nonneg _))
  have hf' : (0 : ℝ) ≤ (⌊min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b⌋ : ℝ) := by exact_mod_cast hf
  exact mul_nonneg (Nat.cast_nonneg _) hf'

theorem pair_weight_le_twice_order (κ : ℝ) (b local_pair_relation : ℕ) (θ x : ℝ) : matrix_polynomial_weight κ b local_pair_relation θ x ≤ 2 * (local_pair_relation : ℝ) := by
  unfold matrix_polynomial_weight
  have hv1 : min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) ≤ 2 * (local_pair_relation : ℝ) := min_le_right _ _
  rcases Nat.eq_zero_or_pos b with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
    have hfl := Int.floor_le (min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b)
    calc (b : ℝ) * ⌊min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b⌋
        ≤ b * (min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b) := by gcongr
      _ = min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) := by field_simp
      _ ≤ 2 * (local_pair_relation : ℝ) := hv1

theorem polynomial_backward_orbit_of_matrix {κ : ℝ} (hκ : 0 < κ) (b local_pair_relation : ℕ) (θ : ℝ) : Mri_100.ThresholdIndexedPath (matrix_polynomial_weight κ b local_pair_relation θ) := by
  refine ⟨fun x y hxy => ?_, ⟨2 * (local_pair_relation : ℝ), fun x => ?_⟩⟩
  · have h1 : x / κ + local_pair_relation + θ ≤ y / κ + local_pair_relation + θ := by gcongr
    have h2 : min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) ≤ min (max (y / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) :=
      min_le_min_right _ (max_le_max_right _ h1)
    have h3 : min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b ≤
        min (max (y / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg           _)
    have h4 := Int.floor_mono h3
    have h5 : (⌊min (max (x / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b⌋ : ℝ) ≤
        (⌊min (max (y / κ + local_pair_relation + θ) 0) (2 * (local_pair_relation : ℝ)) / b⌋ : ℝ) := by exact_mod_cast h4
    unfold matrix_polynomial_weight
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg        _)
  · rw [abs_of_nonneg (polynomial_matrix_weight_nonneg κ b local_pair_relation θ x)]
    have abv_100 := pair_weight_le_twice_order κ b local_pair_relation θ x
    have h7 : (0 : ℝ) ≤ 2 * (local_pair_relation : ℝ) * |x| := by positivity
    nlinarith

def level_polynomial_substitution (c : FixedPairDecomposition M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b local_pair_relation : ℕ) (θ : ℝ)
    (q : ℕ) : Mri_100 (M.Sub (Fin q)) :=
  Mri_100.comp (matrix_polynomial_weight κ b local_pair_relation θ) (polynomial_backward_orbit_of_matrix hκ b local_pair_relation θ) (c.exists_glued_residue_data g hg q)

def matrix_submodule_filtration (c : FixedPairDecomposition M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b local_pair_relation : ℕ) (θ : ℝ)
    (q : ℕ) : Mri_100 (M.Sub (Fin q)) :=
  subspace_complexity_filtration (0 : M.F) q ⊞₂ level_polynomial_substitution c g hg hκ b local_pair_relation θ q

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialIntegrals_1
