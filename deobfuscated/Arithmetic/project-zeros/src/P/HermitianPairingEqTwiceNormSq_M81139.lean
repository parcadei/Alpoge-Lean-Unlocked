module

public import P.ModelPairSubobject_M62985

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : Fin_101.{0} K}

def polynomial_scale_function (κ : ℝ) (b local_pair_relation : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊(x / κ + local_pair_relation + θ) / b⌋

theorem polynomial_backward_orbit_pair {κ : ℝ} (hκ : 0 < κ) (b local_pair_relation : ℕ) (θ : ℝ) : Mri_100.ThresholdIndexedPath (polynomial_scale_function κ b local_pair_relation θ) := by
  refine ⟨fun x y hxy => ?_, ⟨1 / κ + local_pair_relation + |θ| + b, fun x => ?_⟩⟩
  · unfold polynomial_scale_function
    gcongr
  · unfold polynomial_scale_function
    set y : ℝ := x / κ + local_pair_relation + θ with hy
    have key : |(b : ℝ) * ⌊y / b⌋| ≤ |y| + b := by
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · simp [h0]
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
        have h1 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
          have := Int.floor_le (y / b)
          calc (b : ℝ) * ⌊y / b⌋ ≤ b * (y / b) := by gcongr
            _ = y := by field_simp
        have h2 : y - b < (b : ℝ) * ⌊y / b⌋ := by
          have := Int.lt_floor_add_one (y / b)
          calc y - b = b * (y / b - 1) := by field_simp
            _ < b * ⌊y / b⌋ := by gcongr; linarith
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have hyb : |y| ≤ |x| / κ + local_pair_relation + |θ| := by
      have h3 : |x / κ| = |x| / κ := by rw [abs_div, abs_of_pos hκ]
      calc |y| ≤ |x / κ + local_pair_relation| + |θ| := abs_add_le _ _
        _ ≤ |x / κ| + |(local_pair_relation : ℝ)| + |θ| := by gcongr; exact abs_add_le _ _
        _ = |x| / κ + local_pair_relation + |θ| := by rw [h3, abs_of_nonneg (by positivity : (0 : ℝ) ≤ local_pair_relation)]
    have h4 : 0 ≤ ((local_pair_relation : ℝ) + |θ| + b) * |x| := by positivity
    have h5 : |x| / κ = 1 / κ * |x| := by ring
    have abv_100 : 0 ≤ 1 / κ := by positivity
    nlinarith [abs_nonneg x]

def hermitian_pairing_eq_twice_norm_sq (c : FixedPairDecomposition M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b local_pair_relation : ℕ) (θ : ℝ)
    (q : ℕ) : Mri_100 (M.Sub (Fin q)) :=
  Mri_100.comp (polynomial_scale_function κ b local_pair_relation θ) (polynomial_backward_orbit_pair hκ b local_pair_relation θ) (c.exists_glued_residue_data g hg q)

def power_series_map_of_derivations (c : FixedPairDecomposition M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b local_pair_relation : ℕ) (θ : ℝ)
    (q : ℕ) : Mri_100 (M.Sub (Fin q)) :=
  subspace_complexity_filtration (0 : M.F) q ⊞₂ hermitian_pairing_eq_twice_norm_sq c g hg hκ b local_pair_relation θ q

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.ten_input_auxiliary_polynomial
