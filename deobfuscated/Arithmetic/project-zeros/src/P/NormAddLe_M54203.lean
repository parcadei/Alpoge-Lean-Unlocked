module

public import P.PrimeResidueTransform_M13618
public import P.UniformizationIntSmul_M00099

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeDistribution_14

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17
open Ari_102.Pri_101 Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureFilter

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem norm_add_le_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (x y : X) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := norm_add_sq_1 x y
  have hi := (abs_le.1 (abs_bilinear_form_le_1 x y)).2
  have h2 : isi_100 (x ⊞₂ y) ^ 2 ≤ (isi_100 x + isi_100 y) ^ 2 := by
    rw [h]; nlinarith [matrix_norm_nonneg x, matrix_norm_nonneg y]
  exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity [matrix_norm_nonneg x, matrix_norm_nonneg y]) two_ne_zero).1 h2

private theorem norm_finset_sum_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (norm_add_le_1 _ _).trans (add_le_add le_rfl ih)

private theorem entropy_le_card_mul {A : characteristic_locus → ∀ α, ZMod (Q α)} (hA : siegel_uniformization_1 A) {z : ℝ} (hz : ∀ α, Real.log (Q α) ≤ z) :
    H A ≤ Fintype.card (Φ × Fin (r + 1)) * z := by
  rw [siegel_uniformization_1.H hA, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
  calc ∑ α, Real.log (Q α) ≤ ∑ _α : Φ × Fin (r + 1), z := Finset.sum_le_sum fun α _ => hz α
    _ = Fintype.card (Φ × Fin (r + 1)) * z := by simp

theorem admissible_weight_measure_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, nonnegative_function_family_bound sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (exh_100 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : characteristic_locus → ∀ α, ZMod (Q' α)) (A : characteristic_locus → ∀ α, ZMod (Q α)) (h_loc_12507 : siegel_uniformization_1 (exi_114 X A))
    (P : Nat.Primes) (h_loc_14536 : P ∈ sc.ω.S)
    (E : characteristic_locus → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : siegel_uniformization_1 E)
    (h_loc_16937 : ∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    isi_100 (fiber_residue_weight (w := w) P sc.n (radius_weighted_sign_order_data ρ₀ g) E v) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      isi_100 (prime_residue_transform (w := w) P ρ₀ A) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      -(prime_power_residue_family_condition.neg_mul_error_bound sc 3 * isi_100 (prime_residue_transform (w := w) P ρ₀ A)) ≤
        matrix_family_bilinear_form (fiber_residue_weight (w := w) P sc.n (radius_weighted_sign_order_data ρ₀ g) E v) (prime_residue_transform (w := w) P ρ₀ A) := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P h_loc_14536
  set t := fiber_residue_weight (w := w) P sc.n (radius_weighted_sign_order_data ρ₀ g) E v with ht
  set p := prime_residue_transform (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with h_arg_9421
  set u := sc.T ^ (1 / 1000 : ℝ) with h_arg_6372
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) ≤ sc.T := zero_le_one.trans pol_110
  have hu1 : 1 ≤ u := Real.one_le_rpow pol_110 (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hu3 : u ^ 3 ≤ sc.T ^ (1 / 200 : ℝ) := by
    rw [h_arg_6372, ← Real.rpow_natCast, ← Real.rpow_mul adj_101]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hu2 : u ^ 2 ≤ sc.T ^ (1 / 200 : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hu3
  have h_ne_zero_489 : u * u ≤ sc.T := by
    rw [h_arg_6372, ← Real.rpow_add (zero_lt_one.trans_le pol_110)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_6093 : (ϱ : ℝ) ≤ u := by rw [h_arg_9421]; push_cast; exact hρ
  have hcard : (Fintype.card (Φ × Fin (r + 1)) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    rw [hcard]
    have h0 : (0 : ℝ) ≤ Fintype.card Φ := by positivity
    nlinarith
  have hA : siegel_uniformization_1 A := FiniteMeasureModels.uniformization_right h_loc_12507
  have hX : Loc X := h_loc_12507.1.comp Prod.fst
  have h_le_5470 : Indep A X := (siegel_uniformization_1.alg_100 h_loc_12507).symm
  have ha : ∀ φ, sign_order_condition_1 sc.n (radius_weighted_sign_order_data ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have h_loc_1054 : ∀ φ i, ∀ μ ∈ ima_100 (P : ℕ), radius_weighted_sign_order_data ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  have h_loc_7096 : H A ≤ u * u :=
    (entropy_le_card_mul hA exh_100).trans (mul_le_mul_of_nonneg_right hnm hu0)
  have h_loc_17884 : ∀ {Γ : Type} (Z : characteristic_locus → Γ), Loc Z → observable_relation Z A → isi_100 (witt_lift_matrix_condition (w.core P).W' Z) ≤ u := by
    intro Γ Z int_109 h_mem_405
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), local_value_sq_eq int_109]
    calc √(H Z) ≤ √(u * u) := Real.sqrt_le_sqrt ((entropy_le_of_observable hA.1 h_mem_405).trans h_loc_7096)
      _ = u := Real.sqrt_mul_self hu0
  have hpn : isi_100 p ≤ u ^ 2 := by
    rw [hp]
    unfold prime_residue_transform
    refine (norm_add_le_1 _ _).trans ?_
    rw [gauss_valuation_smul]
    have h1 : isi_100 (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A o)) ≤ r * u := by
      refine (norm_finset_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.range r, isi_100 (witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A o))
          ≤ ∑ _i ∈ Finset.range r, u :=
            Finset.sum_le_sum fun i _ => h_loc_17884 _ (hA.1.comp (restrict_residue_prefix i)) (fun o o' h => congrArg (restrict_residue_prefix i) h)
        _ = r * u := by simp
    have h2 := h_loc_17884 A hA.1 (fun o o' h => h)
    calc isi_100 (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A o)) +
          ρ₀ * isi_100 (witt_lift_matrix_condition (w.core P).W' A) ≤ r * u + ρ₀ * u := by gcongr
      _ = ((r : ℝ) + ρ₀) * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
  have h_le_110 : (sc.n : ℝ) * Real.log P ≤ u := by
    have h_loc_19448 := (sc.exists_computable_growth_exponent P h_loc_14536).2
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.prop.pos
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := by gcongr
      _ ≤ u := aev_102.2.1
  have hsq : √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by
    have hx1 : 1 ≤ ((r : ℝ) + 1) * u := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    calc √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P)
        ≤ √((((r : ℝ) + 1) * u) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Fintype.card_fin, mul_assoc]
          push_cast
          calc ((r : ℝ) + 1) * (sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by gcongr
            _ ≤ (((r : ℝ) + 1) * u) ^ 2 := by nlinarith
      _ = ((r : ℝ) + 1) * u := Real.sqrt_sq (by positivity)
  have bounded_field_representation_one : ∀ φ, isi_100 (optional_residue_weight (w.sys P h7) sc.n (radius_weighted_sign_order_data ρ₀ g φ) (fun o l => E o (φ, l)) v) ≤
      ϱ * (((r : ℝ) + 1) * u) := by
    intro φ
    have int_109 := siegel_uniformization_section P sc.n hE φ
    cases v with
    | none =>
      refine (com_125.Cone.uniform_family_integral_bound (w.sys P h7) (fun i => ha φ (Fin.rev i))
        (fun i μ hμ => h_loc_1054 φ (Fin.rev i) μ hμ) int_109).trans ?_
      gcongr
    | some z =>
      refine (com_125.Cone.uniform_family_integral_bound (w.sys P h7) (ha φ) (h_loc_1054 φ) (uniformization_int_smul P sc.n int_109 z)).trans ?_
      gcongr
  have height_comparison_of_auxiliary_hypotheses : isi_100 t ≤ u ^ 3 := by
    rw [ht]
    unfold fiber_residue_weight
    simp only [h7, ↓reduceDIte]
    refine (norm_finset_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ => bounded_field_representation_one φ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card Φ : ℝ) * (ϱ * (((r : ℝ) + 1) * u)) = (Fintype.card Φ * ((r : ℝ) + 1)) * ϱ * u := by ring
      _ ≤ u * u * u := by
          gcongr
          rw [← hcard]; exact hnm
      _ = u ^ 3 := by ring
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have homogeneous_component_mem_move : ∀ g' : residue_coordinate_space, prime_power_lift_condition_reindex g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, smul_fiber_residue_weight P sc.n h7 _ ha v hE g', dist_comm]
    refine (uniformization_pair_comparison P sc.n h7 _ ha h_loc_1054 v hE (hE.prime_power_lift_condition_reindex g')).trans ?_
    have hs := local_residue_uniformization aev_102 P h_loc_14536 hnm X hX E hE h_loc_16937 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := prime_family_scale_estimate X homogeneous_component_mem_move
  have hqp : 0 ≤ matrix_family_bilinear_form q p := by
    rw [hp]
    unfold prime_residue_transform
    refine le_trans ?_ (pairing_box_add_of_opposite q _ _)
    have h1 : ∀ i, matrix_family_bilinear_form q (witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A o)) = 0 := fun i =>
      (bilinear_pair_of_indep (h_le_5470.symm.mono (fun o o' h => h) (fun o o' h => congrArg (restrict_residue_prefix i) h)) hqX).2
    have h2 : matrix_family_bilinear_form q (witt_lift_matrix_condition (w.core P).W' A) = 0 := (bilinear_pair_of_indep h_le_5470.symm hqX).2
    have h3 := sum_bilinear_form_le q (Finset.range r) fun i => witt_lift_matrix_condition (w.core P).W' fun o => restrict_residue_prefix i (A o)
    simp only [h1, Finset.sum_const_zero] at h3
    rw [matrix_family_bilinear_form_smul_right, h2, mul_zero]
    linarith
  have h_loc_8659 : η ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    have he := sc.ramification_index_pos
    have height_bound_prod : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
      (mul_le_mul hΦ h_le_6093 (by positivity) hu0).trans h_ne_zero_489
    have h1 := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NonnegativeLogarithms.scale_error_le_neg_mul_bound aev_102
    have h13 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h_loc_9582 : η = 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
    rw [h_loc_9582]
    have h_loc_20698 : 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 8 * (sc.T * sc.e) := by
      rw [mul_assoc]; gcongr
    have h_loc_17865 : 0 ≤ sc.T * sc.e := by positivity
    have h_loc_21736 : 1000 * (sc.T * sc.e) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by rw [← mul_assoc]; exact h1
    linarith
  have hdist : dist t q ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by rw [dist_comm]; exact hqt.trans h_loc_8659
  refine ⟨height_comparison_of_auxiliary_hypotheses.trans hu3, hpn.trans hu2, ?_⟩
  have hd := (abs_le.1 (pairing_sub_profile_bound p t q)).1
  rw [matrix_family_pairing_comm p q] at hd
  rw [matrix_family_pairing_comm t p]
  have hpn0 := matrix_norm_nonneg p
  nlinarith

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeDistribution_14
