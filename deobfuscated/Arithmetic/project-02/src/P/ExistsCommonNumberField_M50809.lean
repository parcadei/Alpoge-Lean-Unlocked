import P.FgAdjoinAndIsTranscendenceBasis_M69025
import P.ExistsAnalyticPolynomialEvaluation_M86360

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

private theorem exists_preimage_of_mem_map_ring (cl : Bou_101) {g : ℕ} {R : Type} [CommRing R] {C₀ : FixedPairDecomposition R g}
    (ρ : R →+* ℂ) (hρ : Function.Surjective ρ) (wed_100 : (C₀.map ρ).theta_value_entry_nonvanishing) {y : ℂ⸨X⸩} (hy : y ∈ (C₀.map ρ).ring) :
    ∃ y₀ ∈ C₀.ring, map_cell_measure ρ y₀ = y := by
  rw [(cl g ℂ _ wed_100).1] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨C₀.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨z₀, hz, rfl⟩ := hz
    exact ⟨y₀ + z₀, add_mem hy hz, map_add _ _ _⟩
  | smul c y _ hy =>
    obtain ⟨y₀, hy, rfl⟩ := hy
    obtain ⟨c₀, rfl⟩ := hρ c
    exact ⟨c₀ • y₀, smul_mem_of_projector_data c₀ hy, map_cell_measure_smul ρ c₀ y₀⟩

private theorem polynomial_hom_of_constants_and_variables {g k : ℕ} {R : Type} [CommRing R] (C₀ : FixedPairDecomposition R g) (ρ : R →+* ℂ) (a : Fin k → R) :
    (shift C₀ k a).map ρ = shift (C₀.map ρ) k (fun j => ρ (a j)) := by
  rw [← map_laurent_series_eq, shift, map_add, map_sum]
  simp only [map_cell_measure_smul]
  rfl

theorem exists_common_number_field (cl : Bou_101) (fa : witt_homogeneous_certificate) {g k : ℕ} {C : ℂ → FixedPairDecomposition ℂ g} {r : ℝ} (hr : (0 : ℂ) ∈ ball 0 r)
    (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (wed_100 : ∀ s ∈ ball (0 : ℂ) r, (C s).card_mul_error_le = (C 0).card_mul_error_le ∧ (C s).theta_value_entry_nonvanishing) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (C₀ : FixedPairDecomposition (analytic_ball_subalgebra r) g) (φ₀ f₀ : (analytic_ball_subalgebra r)⸨X⸩)
      (h₀ : Fin k → (analytic_ball_subalgebra r)⸨X⸩), C₀.theta_value_entry_nonvanishing ∧ φ₀ ∈ C₀.ring ∧ f₀ ∈ C₀.ring ∧ laurent_series_condition k φ₀ ∧ laurent_series_condition (k + 1) f₀ ∧
      (∀ i, h₀ i ∈ C₀.ring) ∧ (∀ p : ball (0 : ℂ) r, C₀.map (eval_section_at_point p) = C p ∧ φ₀.map (eval_section_at_point p) = shift (C p) k a ∧
        f₀.map (eval_section_at_point p) = (C p).f (k + 1)) ∧ ∀ i, (h₀ i).map (eval_section_at_point ⟨0, hr⟩) = (h i).1 := by
  have : Nonempty (ball (0 : ℂ) r) := ⟨⟨0, hr⟩⟩
  obtain ⟨C₀, hC₀, is_unit_of_matrix_base_change⟩ := fa g _ (analytic_ball_subalgebra r) (C 0).card_mul_error_le (fun p : ball (0 : ℂ) r => C p)
    (fun p => (wed_100 p p.2).symm) fun j w => ⟨_, hd j w, fun _ => rfl⟩
  replace is_unit_of_matrix_base_change : ∀ p : ball (0 : ℂ) r, C₀.map (eval_section_at_point p) = C p := is_unit_of_matrix_base_change
  obtain ⟨-, -, -, hshift, -⟩ := cl g _ C₀ hC₀
  obtain ⟨hφ, hφ'⟩ := (hshift k hk _).2 ⟨fun j => algebraMap ℂ _ (a j), rfl⟩
  obtain ⟨hf, hf'⟩ := (hshift (k + 1) (by omega) (C₀.f (k + 1))).2 ⟨0, by simp [shift]⟩
  have hlift : ∀ i, ∃ y₀ ∈ C₀.ring, map_cell_measure (eval_section_at_point ⟨0, hr⟩) y₀ = (h i).1 := fun i =>
    exists_preimage_of_mem_map_ring cl _ (fun c => ⟨algebraMap ℂ _ c, rfl⟩) (is_unit_of_matrix_base_change _ ▸ (wed_100 0 hr).2) (is_unit_of_matrix_base_change _ ▸ (h i).2)
  choose h₀ hmem hh₀ using hlift
  refine ⟨C₀, _, _, h₀, hC₀, hφ, hf, hφ', hf', hmem, fun p => ⟨is_unit_of_matrix_base_change p, ?_, ?_⟩, hh₀⟩
  · rw [polynomial_hom_of_constants_and_variables, is_unit_of_matrix_base_change]
    rfl
  · rw [← is_unit_of_matrix_base_change]
    rfl

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
