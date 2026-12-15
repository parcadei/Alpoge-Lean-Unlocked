import P.SiegelGeneratorOfLift_M96865
import P.ExistsSeparatingVectorOverBase_M42386

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses
open Fintype (card)

namespace siegel_generator_of_lift

theorem norm_sum_mul_le_exp_pow {N m : ℕ} (hN : 1 ≤ N) (hm : m ≠ 0) (B : ℝ) (a b : Fin N → ℂ)
    (ha : ∀ j, ‖a j‖ ≤ 2 * Real.exp (m * B)) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖∑ j, a j * b j‖ ≤ (2 * N * Real.exp B) ^ m := by
  have h1 : ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := by
    refine (_root_.norm_sum_le _ _).trans ?_
    calc ∑ j, ‖a j * b j‖ ≤ ∑ _j : Fin N, 2 * Real.exp (m * B) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖a j‖ * ‖b j‖ ≤ (2 * Real.exp (m * B)) * 1 :=
                mul_le_mul (ha j) (hb j) (norm_nonneg _) (by positivity)
            _ = 2 * Real.exp (m * B) := mul_one _
      _ = N * (2 * Real.exp (m * B)) := by simp
  have h2 : (2 * N : ℝ) ≤ (2 * N) ^ m := le_self_pow₀ (by norm_cast; omega) hm
  calc ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := h1
    _ = (2 * N) * Real.exp B ^ m := by rw [Real.exp_nat_mul]; ring
    _ ≤ (2 * N) ^ m * Real.exp B ^ m := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 * N * Real.exp B) ^ m := (mul_pow _ _ _).symm

end siegel_generator_of_lift

open siegel_generator_of_lift in
theorem siegel_generator_from_lift : siegel_generator_of_lift := by
  intro h_loc_8475 h_loc_5482 filtered_interpolant finite_point_modification F γ σ E _ _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B R y z q t₀ h_loc_18741 D ω hW hN hy hq hD hlo_117 hω
    h_mem_1307 t ϑ hreg b
  obtain ⟨π, hπ⟩ : ∃ π : E →ₗ[F] F, ∀ a, π a = Algebra.trace F E (ω * (algebraMap F E (D : F) * a)) :=
    ⟨Algebra.trace F E ∘ₗ LinearMap.mulLeft F ω ∘ₗ LinearMap.mulLeft F (algebraMap F E (D : F)), fun _ => rfl⟩
  have h_loc_11465 : (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) = π ∘ z b :=
    funext fun k => (hπ (z b k)).symm
  have h_loc_17736 := CoprimePolynomialSums.regular_map 𝒮 (algebraMap F E) hreg
  have h_loc_22452 : 𝒮.integral_parameter_condition ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (z b) :=
    (hW.2.2.2 E (algebraMap F E ∘ t) (algebraMap F E ϑ) h_loc_17736 b).1
  refine ⟨h_loc_11465 ▸ (h_loc_8475 F E γ σ s r 𝒮 ρ π c t ϑ).2 (z b) h_loc_22452, fun I v hI wed_100 l => ?_⟩
  rw [h_loc_11465] at wed_100 ⊢
  have hIE : 𝒮.row_100 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) I ≠ 0 := by
    rw [CoprimePolynomialSums.map_derivation_coefficient_det]
    exact (map_ne_zero _).2 hI
  obtain ⟨u, hu⟩ := CoprimePolynomialSums.exists_separating_vector_over_base 𝒮 hIE (z b)
  have h_loc_3218 : ∀ l', 𝒮.extended_substitution c t ϑ (Sum.elim (π ∘ z b) (π ∘ u)) l' =
      π (𝒮.extended_substitution (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l') := by
    intro l'
    rw [(h_loc_8475 F E γ σ s r 𝒮 ρ π c t ϑ).1 (Sum.elim (z b) u) l', Sum.comp_elim]
  have hvu : π ∘ u = v := CoprimePolynomialSums.extended_substitution_formula 𝒮 hI (π ∘ z b)
    (fun j => by rw [h_loc_3218, hu j, map_zero]) wed_100
  rw [← hvu, h_loc_3218, hπ]
  set x := algebraMap F E (D : F) *
    𝒮.extended_substitution (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l
  obtain ⟨e, f, he, hff, hfi, hx⟩ := h_loc_5482 F γ σ E s r n N 𝒮 ρ c B y z q t₀ h_loc_18741 D hW hN hy hq hD hlo_117 t ϑ hreg b I u
    hI hu l
  refine ⟨fun w hw => filtered_interpolant F E w n N x ω e f (fun k j => (he k j).1) (fun k j => hff k j w hw) hω hx,
    fun w hw => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (Nat.succ_pos n)) hN
  refine finite_point_modification F E w n x ω (fun k => ∑ j, e k j * algebraMap F E (f k j)) (2 * N * Real.exp B) R (by positivity)
    (fun τ hτ => ⟨fun k => ?_, h_mem_1307 τ⟩) hx
  rw [map_sum]
  simp only [map_mul]
  refine norm_sum_mul_le_exp_pow hN1 (by omega) B _ _ (fun j => (he k j).2 τ) (fun j => ?_)
  have := hfi k j w hw
  rw [← hτ, InfinitePlace.apply] at this
  exact this

end w_arith.Variants_1.FieldPointFunctor.arithmetic_degree_condition_6
