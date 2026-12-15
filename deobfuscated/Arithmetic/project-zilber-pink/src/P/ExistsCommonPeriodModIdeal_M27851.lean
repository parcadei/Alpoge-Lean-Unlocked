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
  local_factorization_card_bound A.toNormalizedMeasureAction hq h hρ v

theorem local_period_pairing_estimate {d : SubspaceDegree A} {C : ℝ} (hA : d.UniformBoxBounds C) (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 2 + 2 * (l ^ 2 * Real.log q) / ρ ≤ δ) :
    dist (bounded_correspondence_of_pairing A (exists_common_period_mod_ideal A l q l₁ l₂ ρ)) (local_measure_element A.toNormalizedMeasureAction l q l₁ l₂) ^ 2 ≤
      12 * δ * √(9 / 2 * (l ^ 2 * Real.log q)) + 9 * δ ^ 2 := by
  obtain ⟨h_loc_20774, integral_field_realization_norm_of_coords⟩ := image_kernel_norm_sq_bound A.toNormalizedMeasureAction l (q := q) (by omega) h
  obtain ⟨S, hS⟩ : ∃ S, 9 / 2 * (l ^ 2 * Real.log q : ℝ) = S := ⟨_, rfl⟩
  rw [hS] at h_loc_20774 ⊢
  have S0 : 0 ≤ S := h_loc_20774 ▸ sq_nonneg _
  have hF : Ari_102.MetricCone.isi_100 (local_measure_element A.toNormalizedMeasureAction l q l₁ l₂) = √S := by
    rw [← h_loc_20774, Real.sqrt_sq (Ari_102.MetricCone.matrix_norm_nonneg _)]
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have hx := (twisted_power_sum_factorization hA l hq ho h hρ).trans (show _ ≤ √S + 3 * δ by rw [hS]; linarith)
  have hx2 := pow_le_pow_left₀ (Ari_102.MetricCone.matrix_norm_nonneg _) hx 2
  have theta_addition_condition_of_plane_curve : ∀ v, S / 3 - √S * δ ≤ Ari_102.MetricCone.matrix_family_bilinear_form (exists_common_period_mod_ideal A l q l₁ l₂ ρ v) (local_measure_element A.toNormalizedMeasureAction l q l₁ l₂) :=
      fun v => by
    have e := Ari_102.MetricCone.pairing_sub_profile_bound (local_measure_element A.toNormalizedMeasureAction l q l₁ l₂) (image_kernel_factorizations A.toNormalizedMeasureAction l q l₁ l₂ v)
      (exists_common_period_mod_ideal A l q l₁ l₂ ρ v)
    rw [dist_comm, hF, Ari_102.MetricCone.matrix_family_pairing_comm (local_measure_element _ _ _ _ _), Ari_102.MetricCone.matrix_family_pairing_comm (local_measure_element _ _ _ _ _), (integral_field_realization_norm_of_coords v).2] at e
    have d := mul_le_mul_of_nonneg_left ((kernel_factorization_log_bound (A := A) (by omega) h hρ v).trans hδ) (Real.sqrt_nonneg S)
    have := (abs_le.1 e).2
    linarith
  have sum := (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => theta_addition_condition_of_plane_curve v).trans
    (pairing_le_correspondence_pairing (fun v => twisted_sum_bounded_filtration ρ _) (local_measure_element A.toNormalizedMeasureAction l q l₁ l₂))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [Ari_102.MetricCone.matrix_family_bilinear_form, h_loc_20774] at sum
  have sq := Real.sq_sqrt S0
  nlinarith

theorem correspondence_perturbation_bound (P : Nat.Primes) {y f f' : Fin 3 → A.M.F} {u : A.M.F} {w : Fin 3 → (A.res P).M.F} {δ : ℝ}
    (add : bounded_correspondence_of_pairing A (fun v => y v ⊞₂ f v) = bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f) (hδ : ∀ v, dist (f v) (f' v) ≤ δ)
    (h₁ : ∀ v, dist (A.map_105 P (y v ⊞₂ f v)) (A.map_105 P (y v) ⊞₂ A.map_105 P (f v)) ≤ 1)
    (h₂ : dist (A.map_105 P (bounded_correspondence_of_pairing A fun v => y v ⊞₂ f v)) (residue_triple_value_1 A P fun v => A.map_105 P (y v ⊞₂ f v)) ≤ 1)
    (h₃ : dist (A.map_105 P (bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f)) (A.map_105 P (bounded_correspondence_of_pairing A y) ⊞₂ A.map_105 P (bounded_correspondence_of_pairing A f)) ≤ 1)
    (h₄ : dist (A.map_105 P (bounded_correspondence_of_pairing A y)) (residue_triple_value_1 A P fun v => A.map_105 P (y v)) ≤ 1) :
    dist (residue_triple_value_1 A P fun v => w v ⊞₂ A.map_105 P (f' v)) (residue_triple_value_1 A P w ⊞₂ A.map_105 P u) ≤
      2 * ∑ v, dist (A.map_105 P (y v)) (w v) + (6 + 3 * δ + dist (bounded_correspondence_of_pairing A f) u) := by
  have red : ∀ a b, dist (A.map_105 P a) (A.map_105 P b) ≤ dist a b := fun a b => by
    simpa using (A.dist_map_to_residue_field_le P).dist_le_mul a b
  have exists_eval_growth_lipschitz := fun z z' => (interpolate_dist_and_size_le (A.res P).mass P integral_block_form_injective z z' (0 : AlgebraicClosure (ZMod P))).1
  have mab_100 : ∀ v, dist (w v ⊞₂ A.map_105 P (f' v)) (A.map_105 P (y v ⊞₂ f v)) ≤
      dist (A.map_105 P (y v)) (w v) + δ + 1 := fun v => by
    have b := Ari_102.MetricCone.dist_translate_scaled_sum (w v) (A.map_105 P (f' v)) (A.map_105 P (y v)) (A.map_105 P (f v))
    have := (red (f' v) (f v)).trans (dist_comm (f' v) (f v) ▸ hδ v)
    have := dist_triangle (w v ⊞₂ A.map_105 P (f' v)) (A.map_105 P (y v) ⊞₂ A.map_105 P (f v)) (A.map_105 P (y v ⊞₂ f v))
    rw [dist_comm (w v)] at b
    linarith [h₁ v, dist_comm (A.map_105 P (y v ⊞₂ f v)) (A.map_105 P (y v) ⊞₂ A.map_105 P (f v))]
  have s₁ : dist (residue_triple_value_1 A P fun v => w v ⊞₂ A.map_105 P (f' v)) (residue_triple_value_1 A P fun v => A.map_105 P (y v ⊞₂ f v)) ≤
      ∑ v, dist (w v ⊞₂ A.map_105 P (f' v)) (A.map_105 P (y v ⊞₂ f v)) := exists_eval_growth_lipschitz _ _
  have s₂ : dist (residue_triple_value_1 A P fun v => A.map_105 P (y v)) (residue_triple_value_1 A P w) ≤ ∑ v, dist (A.map_105 P (y v)) (w v) := exists_eval_growth_lipschitz _ _
  have b₂ := Ari_102.MetricCone.dist_translate_scaled_sum (A.map_105 P (bounded_correspondence_of_pairing A y)) (A.map_105 P (bounded_correspondence_of_pairing A f)) (residue_triple_value_1 A P w) (A.map_105 P u)
  have t₁ := dist_triangle (A.map_105 P (bounded_correspondence_of_pairing A y)) (residue_triple_value_1 A P fun v => A.map_105 P (y v)) (residue_triple_value_1 A P w)
  have t₂ := dist_triangle (A.map_105 P (bounded_correspondence_of_pairing A y ⊞₂ bounded_correspondence_of_pairing A f)) (A.map_105 P (bounded_correspondence_of_pairing A y) ⊞₂ A.map_105 P (bounded_correspondence_of_pairing A f))
    (residue_triple_value_1 A P w ⊞₂ A.map_105 P u)
  have t₃ := dist_triangle (residue_triple_value_1 A P fun v => A.map_105 P (y v ⊞₂ f v)) (A.map_105 P (bounded_correspondence_of_pairing A fun v => y v ⊞₂ f v))
    (residue_triple_value_1 A P w ⊞₂ A.map_105 P u)
  have t₄ := dist_triangle (residue_triple_value_1 A P fun v => w v ⊞₂ A.map_105 P (f' v)) (residue_triple_value_1 A P fun v => A.map_105 P (y v ⊞₂ f v))
    (residue_triple_value_1 A P w ⊞₂ A.map_105 P u)
  rw [add] at t₃ h₂
  rw [dist_comm] at h₂
  simp only [Fin.sum_univ_three] at s₁ s₂ ⊢
  linarith [mab_100 0, mab_100 1, mab_100 2, red (bounded_correspondence_of_pairing A f) u]

end Ari_102.number_field_zeta_condition
