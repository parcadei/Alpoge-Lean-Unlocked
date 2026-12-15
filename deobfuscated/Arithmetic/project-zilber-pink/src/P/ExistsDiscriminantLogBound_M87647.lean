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
  induction S using Finset.cons_induction generalizing b with
  | empty => simp
  | cons i S hi ih =>
    have step := MetricCone.pairing_box_add_of_opposite h (𝒥.comb E b) (𝒥.comb E (P i))
    rw [← 𝒥.weierstrass_operator_add E _ _ hE] at step
    have := ih (b + P i)
    rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc b]
    linarith

theorem card_mul_gram_le_bilinear (eva_108 : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, field_tower_derivation_property_of_uniformity α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * gram_form_eq_quadratic_of_sum η b w ≤ MetricCone.matrix_family_bilinear_form (transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) w) s) (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) b) := by
  have hle : ∀ l m, norm_kronecker_eq_mul (fun j => b (α, l, j)) m ≤ norm_kronecker_eq_mul (fun j => b (γ, l, j)) m := fun l m => by
    have e := hb l m
    rw [field_tower_derivation_property_of_uniformity, sub_eq_zero] at e
    exact NNReal.coe_le_coe.1 e.le
  have key : ∀ t, MetricCone.matrix_family_bilinear_form (𝒥.comb (exists_branched_fibers_and_pullback E α γ t) w) (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) b) = gram_form_eq_quadratic_of_sum η b w :=
    fun t => by
      rw [comb_branch_eq hE eva_108 𝒥 s hle, ← comb_branch_eq hE eva_108 𝒥 t hle,
        bilinear_form_eq_sum_pairings 𝒥 (uniformization_projective_transform hE eva_108 t), gram_form_symmetric_1]
  refine le_trans (le_of_eq ?_) (matrix_form_le_second_coordinate_form T _ s _)
  simp only [key, Finset.sum_const, nsmul_eq_mul]

theorem moment_bound_of_distinct (eva_108 : α ≠ γ) (hK : 𝒥.normalized_moment_condition_1) (hη : 0 < η) (complex_coordinates : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, field_tower_derivation_property_of_uniformity α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • exists_scaled_comparison_maps α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) w) s
    T.card * gram_form_eq_quadratic_of_sum η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * det_scaled_evaluations_eq_smul η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.isi_100 h * L) / p) ≤
      MetricCone.matrix_family_bilinear_form h (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) w) := by
  dsimp only
  obtain ⟨P, hP⟩ : ∃ P : Λ × Fin n → σ × Λ × Fin n → ℝ≥0,
      P = fun x => c x.2 • (lo η x.1).toNNReal • exists_scaled_comparison_maps α γ x.1 x.2 := ⟨_, rfl⟩
  have hw' : w = b + ∑ x, P x := by rw [hw, hP]
  have part : ∀ x : Λ × Fin n,
      (T.card : ℝ) * gram_form_eq_quadratic_of_sum η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * det_scaled_evaluations_eq_smul η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 +
        MetricCone.isi_100 (transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) w) s) * L) / p ≤
      MetricCone.matrix_family_bilinear_form (transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) w) s) (𝒥.comb (exists_branched_fibers_and_pullback E α γ s) (P x)) := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R, R = b + ∑ y ∈ Finset.univ.erase x, P y := ⟨_, rfl⟩
    have split : c x.2 • (lo η x.1).toNNReal • exists_scaled_comparison_maps α γ x.1 x.2 + R = w := by
      rw [hw', hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hP]
      abel
    have directional_data_of_sequence : ∀ l m, field_tower_derivation_property_of_uniformity α γ R l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [hR, hP, torsion_criterion_add_invariant, criterion_sum, criterion_smul, comparison_map_delta eva_108, hb, zero_add]
    have pb := normalized_moment_comb_bound 𝒥 hE eva_108 hK hη complex_coordinates x.1 x.2 (hl x.1 x.1.2) (hc x.2) (R := R)
      (fun l m => by rw [directional_data_of_sequence]; exact Finset.sum_nonneg fun y _ => by positivity)
      (by
        rw [directional_data_of_sequence]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hc0 : ¬ (x.1 = y.1 ∧ (x.2 : ℕ) = y.2) := fun e =>
          hyx (Prod.ext e.1.symm (Fin.ext e.2.symm))
        simp only [hc0, ↓reduceIte, mul_zero]) hT s
    dsimp only at pb
    rw [split] at pb
    have hPx : P x = c x.2 • (lo η x.1).toNNReal • exists_scaled_comparison_maps α γ x.1 x.2 := by rw [hP]
    rw [hPx, gram_form_smul_3, gram_form_smul_3]
    rw [gram_form_smul_3, gram_form_smul_3] at pb
    linarith
  have parts := cone_pairing_comb_le 𝒥 (uniformization_projective_transform hE eva_108 s) Finset.univ b P
    (transcendental_second_coordinate T (fun v => 𝒥.comb (exists_branched_fibers_and_pullback E α γ v) w) s)
  rw [← hw'] at parts
  have algebraic_relation_of_cofinite_specializations := card_mul_gram_le_bilinear 𝒥 hE eva_108 hb w T s
  have tot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => part x
  have witt_linear_map : gram_form_eq_quadratic_of_sum η (b + ∑ x, P x) w = gram_form_eq_quadratic_of_sum η b w + ∑ x, gram_form_eq_quadratic_of_sum η (P x) w := by
    rw [gram_form_add_left, gram_form_sum_left]
  rw [← hw'] at witt_linear_map
  have cs : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * det_scaled_evaluations_eq_smul η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * det_scaled_evaluations_eq_smul η) := by
    rw [← Finset.sum_coe_sort Λ, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cs, Finset.sum_const,
    Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul] at tot
  rw [witt_linear_map, mul_add]
  push_cast at tot ⊢
  linarith

theorem weighted_transfer_sum_bound (hη : 0 < η) (complex_coordinates : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : MetricCone.isi_100 (𝒥.comb E (eventually_transfer_to_alg_closed_fields η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (comb_integral_test_le_weight_sum 𝒥 hE (linear_coeff_bound_nonneg hη complex_coordinates) (linear_coefficient_le_one hη complex_coordinates) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlo : ∀ l : Λ, ((lo η l).toNNReal : ℝ) ≤ L := fun l => by
    rw [coe_to_nnreal_lo complex_coordinates (fun x hx => (hl x hx).1)]
    exact (lo_le_specialization hη (hl l l.2).1).trans (hl l l.2).2
  calc ∑ q, (eventually_transfer_to_alg_closed_fields η Λ a q : ℝ) ≤ ∑ q : σ × Λ × Fin n, (a (q.1, q.2.2) : ℝ) * L :=
        Finset.sum_le_sum fun q _ => by
          simp only [eventually_transfer_to_alg_closed_fields, NNReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hlo q.2.1) (a _).2
    _ = (∑ q, (a q : ℝ)) * (Λ.card * L) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

omit hE

theorem card_mul_bound_nonneg (hη : 0 < η) (complex_coordinates : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ specialize_at_vanishing_parameter η x ≤ L) :
    0 ≤ Λ.card * L := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      ((lo_pos_and_le complex_coordinates (hl x hx).1).le.trans ((lo_le_specialization hη (hl x hx).1).trans (hl x hx).2))

theorem exists_discriminant_log_bound {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (h_loc_22077 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL : 0 ≤ L := by
    by_contra hL
    nlinarith
  have h1 : H * L ≤ k * (n * (S * (m * L))) * L := mul_le_mul_of_nonneg_right hH hL
  rw [← mul_div_assoc]
  gcongr ?_ / _
  have key : 0 ≤ (2 * n * k * L ^ 2 : ℝ) * ((2 + 2 * n) * (m ^ 2 + m + 1) + n * S * (2 * m + 1)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hS) (by positivity)))
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hmn]

end Ari_102.number_field_zeta_condition.ResidueIntegration_1
