module

public import P.TranscendentalSecondCoordinate_M78494

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.ResidueIntegration_1
open MetricCone PrimeLocalAnalysis Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeLocalAnalysis.NormalizedMomentBounds W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω δ => E δ ω)
include hE

theorem cone_pairing_comb_le {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    MetricCone.matrix_family_bilinear_form h (𝒥.comb E b) + ∑ x ∈ S, MetricCone.matrix_family_bilinear_form h (𝒥.comb E (P x)) ≤
      MetricCone.matrix_family_bilinear_form h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.weierstrass_operator_add E (P x) _ hE]
    linarith [pairing_box_add_of_opposite h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]

theorem card_mul_gram_le_bilinear (eva_108 : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, field_tower_derivation_property_of_uniformity α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * gram_form_eq_quadratic_of_sum η b w ≤ MetricCone.matrix_family_bilinear_form (transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) w) s) (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) b) := by
  have const : ∀ t, 𝒥.comb (exists_branched_fibers_and_pullback E α γ t) b = 𝒥.comb E b := fun t =>
    comb_branch_eq hE eva_108 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (matrix_form_le_second_coordinate_form T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, bilinear_form_eq_sum_pairings 𝒥 (uniformization_projective_transform hE eva_108 v), gram_form_symmetric_1]

theorem moment_bound_of_distinct (eva_108 : α ≠ γ) (hK : 𝒥.normalized_moment_condition_1) (hη : 0 < η) (complex_coordinates : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, field_tower_derivation_property_of_uniformity α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • exists_scaled_comparison_maps α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) w) s
    T.card * gram_form_eq_quadratic_of_sum η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * det_scaled_evaluations_eq_smul η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L) / p) ≤
      MetricCone.matrix_family_bilinear_form h (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) w) := by
  intro h
  set P := fun x : Λ × Fin n => c x.2 • (lo η x.1).toNNReal • exists_scaled_comparison_maps α γ x.1 x.2
  have parts : ∀ x, T.card * gram_form_eq_quadratic_of_sum η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * det_scaled_evaluations_eq_smul η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L) / p ≤ MetricCone.matrix_family_bilinear_form h (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) (P x)) := by
    intro x
    have split : P x + (b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have com_108 : ∀ l m, field_tower_derivation_property_of_uniformity α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [torsion_criterion_add_invariant, hb, criterion_sum, P, criterion_smul, comparison_map_delta eva_108, zero_add]
    have := normalized_moment_comb_bound 𝒥 hE eva_108 hK hη complex_coordinates x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [com_108]; positivity)
      (by
        rw [com_108]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : gram_form_eq_quadratic_of_sum η w w = gram_form_eq_quadratic_of_sum η b w + ∑ x, gram_form_eq_quadratic_of_sum η (P x) w := by
    nth_rw 1 [hw]
    rw [gram_form_add_left, gram_form_sum_left]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * det_scaled_evaluations_eq_smul η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * det_scaled_evaluations_eq_smul η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have constraint_indicator_product := cone_pairing_comb_le 𝒥 (uniformization_projective_transform hE eva_108 s) Finset.univ b P h
  rw [← hw] at constraint_indicator_product
  have := card_mul_gram_le_bilinear 𝒥 hE eva_108 hb w T s
  rw [norm, mul_add]
  linarith

theorem weighted_transfer_sum_bound (hη : 0 < η) (complex_coordinates : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : MetricCone.isi_100 (𝒥.comb E (eventually_transfer_to_alg_closed_fields η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (comb_integral_test_le_weight_sum 𝒥 hE (linear_coeff_bound_nonneg hη complex_coordinates) (linear_coefficient_le_one hη complex_coordinates) _).trans ?_
  gcongr
  have finite_evaluation_bound : ∑ l : Λ, lo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (lo_le_specialization hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left finite_evaluation_bound (by positivity))
  simp only [Fintype.sum_prod_type, eventually_transfer_to_alg_closed_fields, NNReal.coe_mul, coe_to_nnreal_lo complex_coordinates fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

theorem card_mul_bound_nonneg (hη : 0 < η) (complex_coordinates : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (lo_pos_and_le complex_coordinates (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (lo_le_specialization hη (hl x hx).1).trans (hl x hx).2

theorem exists_discriminant_log_bound {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h_loc_22077 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end Ari_102.number_field_zeta_condition.ResidueIntegration_1
