import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631
import P.LogPlaceCoordinateOfNe_M47694

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem specialization_eq_theta_tsum (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : exists_aeval_compatible_specialization S w A Y = ∑' a : S, w a * theta_series_lattice_term A (a : K) Y := by
  unfold exists_aeval_compatible_specialization theta_series_lattice_term
  exact tsum_congr fun a => by ring

theorem unit_translate_polynomial (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    split_index_polynomial A y * theta_series_lattice_term A ((ε : K) * a) (fun v ↦ t * log_place_coordinate y v) =
      real_place_product A ((ε : 𝓞 K) : K) * (split_index_polynomial A (y + logEmbedding K (Additive.ofMul ε)) *
        theta_series_lattice_term A a (fun v ↦ t * log_place_coordinate (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hε : (ε : K) ≠ 0 := coe_ne_zero ε
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v => pos_iff.mpr hε
  have hu : ∀ v, log_place_coordinate (y + logEmbedding K (Additive.ofMul ε)) v =
      log_place_coordinate y v * v (ε : K) ^ 2 := by
    intro v
    unfold log_place_coordinate
    rw [log_place_coordinate_add_unit, Real.exp_add, two_mul, Real.exp_add, Real.exp_log (hpos v)]
    ring
  have hU : split_index_polynomial A (y + logEmbedding K (Additive.ofMul ε)) =
      split_index_polynomial A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold split_index_polynomial
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [log_place_coordinate_add_unit, add_div, Real.exp_add]
    congr 1
    rw [show 2 * Real.log (v.1 (ε : K)) / 2 = Real.log (v.1 (ε : K)) by ring,
      Real.exp_log (hpos v.1)]
  have h_loc_25190 : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      real_place_product A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold real_place_product
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs]
    unfold complex_phase_2
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
  have height_bound_prod : (∏ v ∈ A, ((embedding_of_isReal v.2 ((ε : K) * a) : ℝ) : ℂ)) =
      (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) *
        ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul]
    push_cast
    ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (∑ v : InfinitePlace K, (v.mult : ℝ) * (t * log_place_coordinate y v) * v ((ε : K) * a) ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) *
        (t * log_place_coordinate (y + logEmbedding K (Additive.ofMul ε)) v) * v a ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu, map_mul]
    ring
  unfold theta_series_lattice_term
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, height_bound_prod, h_loc_25190, hU]
  ring

theorem weighted_unit_translation (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    split_index_polynomial A (y + logEmbedding K (Additive.ofMul ε)) *
        exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ t * log_place_coordinate (y + logEmbedding K (Additive.ofMul ε)) v) =
      split_index_polynomial A y * exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ t * log_place_coordinate y v) := by
  have hmem : ∀ (u : (𝓞 K)ˣ) (a : K), a ∈ (S : Set K) → (u : K) * a ∈ (S : Set K) := by
    intro u a ha
    have h := Submodule.smul_mem (S : Submodule (𝓞 K) K) (u : 𝓞 K) ha
    rw [Algebra.smul_def] at h
    exact h
  have hinv : ∀ b : K, ((ε⁻¹ : (𝓞 K)ˣ) : K) * ((ε : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, inv_mul_cancel]
    simp
  have hinv' : ∀ b : K, (ε : K) * (((ε⁻¹ : (𝓞 K)ˣ) : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, mul_inv_cancel]
    simp
  let e : (S : Set K) ≃ (S : Set K) :=
    { toFun := fun a => ⟨(ε : K) * a, hmem ε a a.2⟩
      invFun := fun a => ⟨((ε⁻¹ : (𝓞 K)ˣ) : K) * a, hmem ε⁻¹ a a.2⟩
      left_inv := fun a => Subtype.ext (hinv a)
      right_inv := fun a => Subtype.ext (hinv' a) }
  rw [specialization_eq_theta_tsum, specialization_eq_theta_tsum,
    ← e.tsum_eq (fun a => w a * theta_series_lattice_term A (a : K) (fun v ↦ t * log_place_coordinate y v)),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ = split_index_polynomial A y * (w ((ε : K) * a) * theta_series_lattice_term A ((ε : K) * a) _)
  rw [mul_left_comm (split_index_polynomial A y), unit_translate_polynomial, ← mul_assoc (w _) (real_place_product _ _),
    hunit ε a a.2]
  ring

end graded_family_bound_2

end Deduction_1
