module

public import P.BoundedCorrespondenceOfPairing_M84723

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

variable {A : DenseRationalPlaceSystem} {q l₁ l₂ ρ : ℕ} {l : ℝ≥0}
variable (A) in
abbrev exists_common_period_mod_ideal (l : ℝ≥0) (q l₁ l₂ ρ : ℕ) (v : Fin 3) : A.M.F := exists_nonzero_twisted_power_sum ρ (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v)

theorem kernel_factorization_log_bound (hq : 2 ≤ q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (exists_common_period_mod_ideal A l q l₁ l₂ ρ v) (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ :=
  local_factorization_card_bound _ hq h hρ v

theorem local_period_pairing_estimate {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (bounded_correspondence_of_pairing A (exists_common_period_mod_ideal A l q l₁ l₂ ρ)) (local_measure_element A.toNormalizedMeasureAction l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨hs, wed_100⟩ := image_kernel_norm_sq_bound A.toNormalizedMeasureAction l (by omega : 2 ≤ q) h
  set u := local_measure_element A.toNormalizedMeasureAction l q l₁ l₂
  have up : MetricCone.isi_100 (bounded_correspondence_of_pairing A (exists_common_period_mod_ideal A l q l₁ l₂ ρ)) ≤ MetricCone.isi_100 u + 3 * δ := by
    have := twisted_power_sum_factorization hA l hq ho h hρ
    rw [← hs, Real.sqrt_sq (matrix_norm_nonneg u)] at this
    exact this.trans (by linarith)
  have one : ∀ v, 3 / 2 * (l ^ 2 * Real.log q) - MetricCone.isi_100 u * δ ≤ MetricCone.matrix_family_bilinear_form (exists_common_period_mod_ideal A l q l₁ l₂ ρ v) u := fun v => by
    have h₁ := pairing_sub_le_dist_mul_norm u (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v) (exists_common_period_mod_ideal A l q l₁ l₂ ρ v)
    have h₂ := mul_le_mul_of_nonneg_left ((kernel_factorization_log_bound (A := A) (l := l) (by omega : 2 ≤ q) h hρ v).trans hδ) (matrix_norm_nonneg u)
    rw [MetricCone.matrix_family_pairing_comm u, MetricCone.matrix_family_pairing_comm u, (wed_100 v).2, dist_comm] at h₁
    linarith
  have low := pairing_le_correspondence_pairing (f := exists_common_period_mod_ideal A l q l₁ l₂ ρ) (fun v => twisted_sum_bounded_filtration ρ _) u
  rw [Fin.sum_univ_three] at low
  rw [← hs, Real.sqrt_sq (matrix_norm_nonneg u), dist_sq_eq_symm_integral]
  have := pow_le_pow_left₀ (matrix_norm_nonneg _) up 2
  nlinarith [one 0, one 1, one 2]

theorem correspondence_perturbation_bound (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : bounded_correspondence_of_pairing A (fun v => y v ⊞₂ f v) = bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.map_105 P (y v ⊞₂ f v)) (A.map_105 P (y v) ⊞₂ A.map_105 P (f v)) ≤ 1)
    (h₂ : dist (A.map_105 P (bounded_correspondence_of_pairing A fun v => y v ⊞₂ f v)) (residue_triple_value_1 A P fun v => A.map_105 P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.map_105 P (bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f)) (A.map_105 P (bounded_correspondence_of_pairing A y) ⊞₂ A.map_105 P (bounded_correspondence_of_pairing A f)) ≤ 1)
    (h₄ : dist (A.map_105 P (bounded_correspondence_of_pairing A y)) (residue_triple_value_1 A P fun v => A.map_105 P (y v)) ≤ 1) :
    dist (residue_triple_value_1 A P fun v => w v ⊞₂ A.map_105 P (f' v)) (residue_triple_value_1 A P w ⊞₂ A.map_105 P u) ≤
      2 * ∑ v, dist (A.map_105 P (y v)) (w v) + (6 + 3 * δ + dist (bounded_correspondence_of_pairing A f) u) := by
  have red : ∀ x x', dist (A.map_105 P x) (A.map_105 P x') ≤ dist x x' := fun x x' => by
    simpa using (DenseRationalPlaceSystem.dist_map_to_residue_field_le P).dist_le_mul x x'
  have exists_eval_growth_lipschitz : ∀ z z', dist (residue_triple_value_1 A P z) (residue_triple_value_1 A P z') ≤ ∑ v, dist (z v) (z' v) := fun z z' =>
    (interpolate_dist_and_size_le (A.res P).mass P integral_block_form_injective z z' _).1
  have scaled_pair_sum : ∀ v, dist (A.map_105 P (y v ⊞₂ f v)) (w v ⊞₂ A.map_105 P (f' v)) ≤
      dist (A.map_105 P (y v)) (w v) + (1 + δ) := fun v => by
    have := dist_triangle (A.map_105 P (y v ⊞₂ f v)) (A.map_105 P (y v) ⊞₂ A.map_105 P (f v)) (w v ⊞₂ A.map_105 P (f' v))
    linarith [dist_translate_scaled_sum (A.map_105 P (y v)) (A.map_105 P (f v)) (w v) (A.map_105 P (f' v)), red (f v) (f' v), hδ v, h₁ v]
  have s₁ := exists_eval_growth_lipschitz (fun v => A.map_105 P (y v ⊞₂ f v)) fun v => w v ⊞₂ A.map_105 P (f' v)
  have s₂ := exists_eval_growth_lipschitz (fun v => A.map_105 P (y v)) w
  have s₃ := dist_translate_scaled_sum (A.map_105 P (bounded_correspondence_of_pairing A y)) (A.map_105 P (bounded_correspondence_of_pairing A f)) (residue_triple_value_1 A P w) (A.map_105 P u)
  have s₄ := dist_triangle (A.map_105 P (bounded_correspondence_of_pairing A y)) (residue_triple_value_1 A P fun v => A.map_105 P (y v)) (residue_triple_value_1 A P w)
  have s₅ := dist_triangle4 (residue_triple_value_1 A P fun v => w v ⊞₂ A.map_105 P (f' v)) (A.map_105 P (bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f))
    (A.map_105 P (bounded_correspondence_of_pairing A y) ⊞₂ A.map_105 P (bounded_correspondence_of_pairing A f)) (residue_triple_value_1 A P w ⊞₂ A.map_105 P u)
  have s₆ := dist_triangle_left (residue_triple_value_1 A P fun v => w v ⊞₂ A.map_105 P (f' v)) (A.map_105 P (bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f))
    (residue_triple_value_1 A P fun v => A.map_105 P (y v ⊞₂ f v))
  rw [add, dist_comm] at h₂
  rw [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [scaled_pair_sum 0, scaled_pair_sum 1, scaled_pair_sum 2, red (bounded_correspondence_of_pairing A f) u]

end Ari_102.number_field_zeta_condition
