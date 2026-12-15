module
public import P.FiniteFamilyType_M31606
public import P.DyadicRootCertificates_M44890
public import P.ExistsLogScale_M46844
public import P.FamilyCoordinateLeRank_M49100
public import P.ResidueConditionMono_M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

open Classical

private def adjoint_intertwining_3 {Φ : Type} {r h₀ : ℕ} (x : AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀)) : Prop :=
  (((x.1.2 : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * coordinates_of_weight_operator (1 / 20) r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ (1 / 20 : ℝ) * 2 ^ h₀ / 70)

private def admissible_scale_index_equiv (Φ : Type) (r h₀ : ℕ) :
    finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1) ≃ {x : AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀) // adjoint_intertwining_3 x} where
  toFun a := ⟨(((a.1.1, Fin.rev a.2), a.1.2.1.1), a.1.2.1.2), a.1.2.2⟩
  invFun x := ((x.1.1.1.1, (⟨(x.1.1.2, x.1.2), x.2⟩ : bounded_configuration_type (1 / 20) r h₀)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨φ, ⟨⟨l, lv⟩, hk⟩⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, lv⟩, hx⟩ := x
    simp

private def admissible_scale_complement_equiv (Φ : Type) (r h₀ : ℕ) :
    (finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1)) ⊕ {x : AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀) // ¬ adjoint_intertwining_3 x} ≃
      AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀) :=
  (Equiv.sumCongr (admissible_scale_index_equiv Φ r h₀) (Equiv.refl _)).trans (Equiv.sumCompl adjoint_intertwining_3)

private theorem dyadic_certificate_scale {h η : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) :
    (fun a => dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := r) h η) (admissible_scale_complement_equiv Φ r h₀ (Sum.inl a))) =
      indexed_root_certificate r (indexed_scale_count η (1 / 20) r h₀ (Φ := Φ)) := by
  funext a
  obtain ⟨⟨φ, x⟩, s⟩ := a
  change dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := r) h η) (((φ, Fin.rev s), x.1.1), x.1.2) = _
  rw [dyadic_certificate_of_small_beta hh (by norm_num) (by norm_num) φ (Fin.rev s) x]
  congr 1
  simp only [configuration_index_pair, Prod.mk.injEq, true_and]
  ext
  simp only [Fin.val_rev]
  omega


private theorem finite_family_card_bounds (Φ : Type) [Fintype Φ] [Nonempty Φ] {r h₀ : ℕ} (hlo_156 : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (Fintype.card (AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) ≤
        640000 * Fintype.card (finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1)) ∧
      0 < Fintype.card (finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1)) := by
  have hN : 100000 ≤ 2 ^ h₀ := by exact_mod_cast hlo_156
  have hW : (coordinates_of_weight_operator (1 / 20) r / 400 : ℕ) ≤ coordinates_of_weight_operator (1 / 20) r := Nat.div_le_self _ _
  let f : Fin (coordinates_of_weight_operator (1 / 20) r / 400 + 1) × Fin (2 ^ h₀ / 1400) → bounded_configuration_type (1 / 20) r h₀ := fun p =>
    ⟨(⟨p.1, by have := p.1.isLt; omega⟩, ⟨p.2, by have := p.2.isLt; omega⟩), by
      constructor
      · have h1 : (p.1 : ℕ) ≤ coordinates_of_weight_operator (1 / 20) r / 400 := by have := p.1.isLt; omega
        calc ((p.1 : ℕ) : ℝ) ≤ ((coordinates_of_weight_operator (1 / 20) r / 400 : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ (coordinates_of_weight_operator (1 / 20) r : ℝ) / 400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * coordinates_of_weight_operator (1 / 20) r / 20 := by ring
      · have h2 : (p.2 : ℕ) + 1 ≤ 2 ^ h₀ / 1400 := p.2.isLt
        calc ((p.2 : ℕ) : ℝ) + 1 = (((p.2 : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ ((2 ^ h₀ : ℕ) : ℝ) / 1400 := Nat.cast_div_le
          _ = (1 / 20 : ℝ) * 2 ^ h₀ / 70 := by push_cast; ring⟩
  have hf : Function.Injective f := by
    intro p p' hpp
    have h := congrArg (fun x : bounded_configuration_type (1 / 20) r h₀ => ((x.1.1 : ℕ), (x.1.2 : ℕ))) hpp
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hK := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hK ⊢
  have hΦ : 0 < Fintype.card Φ := Fintype.card_pos
  have hb : 71 ≤ 2 ^ h₀ / 1400 := by omega
  have ha : coordinates_of_weight_operator (1 / 20) r + 1 ≤ 400 * (coordinates_of_weight_operator (1 / 20) r / 400 + 1) := by omega
  have hb' : 2 ^ h₀ ≤ 1600 * (2 ^ h₀ / 1400) := by omega
  have h_loc_3471 : (coordinates_of_weight_operator (1 / 20) r + 1) * 2 ^ h₀ ≤ 640000 * Fintype.card (bounded_configuration_type (1 / 20) r h₀) :=
    calc (coordinates_of_weight_operator (1 / 20) r + 1) * 2 ^ h₀ ≤ (400 * (coordinates_of_weight_operator (1 / 20) r / 400 + 1)) * (1600 * (2 ^ h₀ / 1400)) :=
          Nat.mul_le_mul ha hb'
      _ = 640000 * ((coordinates_of_weight_operator (1 / 20) r / 400 + 1) * (2 ^ h₀ / 1400)) := by ring
      _ ≤ 640000 * Fintype.card (bounded_configuration_type (1 / 20) r h₀) := Nat.mul_le_mul_left _ hK
  have h_loc_13761 : 0 < Fintype.card (bounded_configuration_type (1 / 20) r h₀) :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (by omega)) hK
  refine ⟨?_, by positivity⟩
  have log_height_nat_cast_le_finrank_mul : Fintype.card Φ * (r + 1) * (coordinates_of_weight_operator (1 / 20) r + 1) * 2 ^ h₀ ≤
      640000 * (Fintype.card Φ * Fintype.card (bounded_configuration_type (1 / 20) r h₀) * (r + 1)) := by
    calc Fintype.card Φ * (r + 1) * (coordinates_of_weight_operator (1 / 20) r + 1) * 2 ^ h₀ =
          Fintype.card Φ * (r + 1) * ((coordinates_of_weight_operator (1 / 20) r + 1) * 2 ^ h₀) := by ring
      _ ≤ Fintype.card Φ * (r + 1) * (640000 * Fintype.card (bounded_configuration_type (1 / 20) r h₀)) :=
          Nat.mul_le_mul_left _ h_loc_3471
      _ = 640000 * (Fintype.card Φ * Fintype.card (bounded_configuration_type (1 / 20) r h₀) * (r + 1)) := by ring
  exact_mod_cast log_height_nat_cast_le_finrank_mul

private theorem box_error_nonneg {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] {P : σ → RootEnumerationCertificate} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ}
    (s : RationalBoxApproximation w sc h η P q D R o ε) : 0 ≤ ε := by
  obtain ⟨E, -, -, hE, -⟩ := Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation (Box q) ∅
  have h1 := s.mab_100 E hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

private theorem constant_modulus_box_estimate {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → RootEnumerationCertificate} {qs : ℕ} [NeZero qs]
    {y : Inv_100 w (Box fun _ : σ => qs)} {δ : ℝ}
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hS : finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc)
    (h_loc_852 : ∀ α, (P α).AffineRelationSystem m k₀ k₁) (h_mem_2319 : Real.log qs + 30 * Real.log sc.T ≤ U)
    (hlo : lo + 30 * Real.log sc.T ≤ U) (hA : prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η P) y lo U δ) : 0 ≤ δ := by
  have hlo_156 : (2 : ℝ) ≤ 10 ^ 5000 :=
    calc (2 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := le_trans hlo_156 hT.1
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_loc_3903 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) polynomial_relation_iff
  have h_loc_5194 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqs : (1 : ℝ) ≤ qs := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne qs)
  have hlq : 0 ≤ Real.log qs := Real.log_nonneg hqs
  set a := max lo (Real.log qs + 10 * Real.log sc.T) with ha
  have ha0 : 0 ≤ a := le_max_of_le_right (by linarith)
  have haU : a ≤ U - Real.log 2 := max_le (by linarith) (by linarith)
  have h_loc_7203 : 1 ≤ Real.exp a := Real.one_le_exp ha0
  set Q₀ : ℕ := ⌈Real.exp a⌉₊ with h_monic_37
  have h_loc_3705 : Real.exp a ≤ Q₀ := Nat.le_ceil _
  have h_lt_421 : (0 : ℝ) < Q₀ := lt_of_lt_of_le (by linarith) h_loc_3705
  have : NeZero Q₀ := ⟨by exact_mod_cast h_lt_421.ne'⟩
  have h_le_3344 : (Q₀ : ℝ) ≤ 2 * Real.exp a := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have level_ne_one : a ≤ Real.log Q₀ := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) h_loc_3705
  have exc_100 : Real.log Q₀ ≤ U := by
    calc Real.log Q₀ ≤ Real.log (2 * Real.exp a) := Real.log_le_log h_lt_421 h_le_3344
      _ = Real.log 2 + a := by rw [Real.log_mul (by norm_num) (Real.exp_pos a).ne', Real.log_exp]
      _ ≤ U := by linarith
  have h_loc_15676 : (qs : ℝ) * sc.T ^ 10 ≤ Q₀ := by
    have hpos : 0 < (qs : ℝ) * sc.T ^ 10 := by positivity
    have exh_100 : Real.log ((qs : ℝ) * sc.T ^ 10) ≤ a := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      exact le_max_right _ _
    calc (qs : ℝ) * sc.T ^ 10 = Real.exp (Real.log ((qs : ℝ) * sc.T ^ 10)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr exh_100
      _ ≤ Q₀ := h_loc_3705
  have h_loc_22453 : lo ≤ Real.log Q₀ := (le_max_left _ _).trans level_ne_one
  have hU' : Real.log Q₀ ≤ U + 30 * Real.log sc.T := by linarith
  have J : ∀ α, w.InvariantPairApproximation sc Q₀ (root_window_weight h η P α) := fun α =>
    Classical.choice ((hS (P α) (h_loc_852 α)).1 Q₀ h_loc_22453 hU')
  have h_loc_16413 := hA (fun _ => Q₀) (fun _ => h_loc_15676) (fun _ => ⟨h_loc_22453, exc_100⟩) J
  obtain ⟨E, -, -, hE, -⟩ := Ari_102.PrimeLocalAnalysis.finsupp_dual_coordinate_relation ((Box fun _ : σ => Q₀) × Box fun _ : σ => qs) ∅
  have h1 := h_loc_16413.2 (fun o => (E o).1) (fun o => (E o).2) hE
  have h2 : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact (mul_nonneg_iff_of_pos_right h2).mp (dist_nonneg.trans h1)

theorem exists_modular_divisibility_exponent : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {r h₀ : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ hle_112 : ℝ},
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e ≤ (sc.T ^ c)⁻¹ → finite_ball_condition w sc h η r k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := r) h η) α).AffineRelationSystem r k₀ k₁) →
    0 < h → 1 ≤ r → (10 : ℝ) ^ 5 ≤ 2 ^ h₀ →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (Fintype.card (AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → R ≤ S₁ / 2 →
    (Fintype.card (AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log qs + 30 * Real.log sc.T ≤ U → lo + (c + 60 + 30 * h₀) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : RationalBoxApproximation w sc h η (dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := r) h η)) (fun _ => qs) D R o ε,
      ∃ s' : RationalBoxApproximation w sc h η (indexed_root_certificate r (indexed_scale_count η (1 / 20) r h₀ (Φ := Φ))) (fun _ => qs)
          (D + S₁ ^ 6 * Real.log S) (R + hle_112) (o + 2 * hle_112) (800 * ε + o₁ sc),
        ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := r) h η))) s.y lo U δ →
          prime_power_residue_family_condition.siegel_scale_bounds sc (indexed_count_weight h η r (indexed_scale_count η (1 / 20) r h₀ (Φ := Φ))) s'.y lo (U - 10 * Real.log sc.T)
            (800 * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.box_reindex_scale_bound
  refine ⟨c, ?_⟩
  intro w sc h η k₀ k₁ lo U zc z r h₀ Φ _ _ _ qs _ D R o ε S S₁ hle_112 hT he hS h_loc_852 hh hr hlo_156 bounded_integral_weighted_coeff hqz hz h_arg_6417 hcard
    h_loc_4634 hR h_mem_621 hD h_mem_2319 prime_lower_bound hUT s
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_loc_12695 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hloc : lo + ((c : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc' : (c : ℝ) + 30 ≤ (c : ℝ) + 60 + 30 * (h₀ : ℝ) := by
      have h_le_5240 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀
      linarith
    linarith [mul_le_mul_of_nonneg_right hc' h_loc_3903]
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : (30 : ℝ) ≤ (c : ℝ) + 30) h_loc_3903]
  obtain ⟨h_loc_13512, hpos⟩ := finite_family_card_bounds Φ (r := r) hlo_156
  obtain ⟨s₁, -, h_arg_3460⟩ := hc (admissible_scale_complement_equiv Φ r h₀) hT he hS h_loc_852 (fun _ => bounded_integral_weighted_coeff) (fun _ => hqz) hz hcard h_loc_4634 hR
    h_mem_621 hD (fun _ => h_mem_2319) hloc h_arg_6417 hUT hpos s
  have hsq : Real.sqrt ((Fintype.card (AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1))) ≤ 800 := by
    have hp : (0 : ℝ) < Fintype.card (finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1)) := by exact_mod_cast hpos
    calc _ ≤ Real.sqrt 640000 := Real.sqrt_le_sqrt ((div_le_iff₀ hp).mpr h_loc_13512)
      _ = 800 := by rw [show (640000 : ℝ) = 800 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hε : 0 ≤ ε := box_error_nonneg s
  obtain ⟨s₂, hy₂⟩ := RationalBoxApproximation.exists_box_approximation_of_eq (dyadic_certificate_scale (η := η) (h₀ := h₀) (Φ := Φ) hh) s₁
  obtain ⟨s₃, h_ne_zero_942⟩ := RationalBoxApproximation.mono (ε' := 800 * ε + o₁ sc) le_rfl le_rfl le_rfl
    (by nlinarith [Real.sqrt_nonneg ((Fintype.card (AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1)))]) s₂
  refine ⟨s₃, fun δ hδ => ?_⟩
  have prime_bound_le : 0 ≤ δ := constant_modulus_box_estimate hT hS h_loc_852 h_mem_2319 hlo hδ
  have h1 := h_arg_3460 δ hδ
  rw [h_ne_zero_942, hy₂]
  have hst : root_window_weight h η (fun a => dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := 1 / 20) (r := r) h η)
      (admissible_scale_complement_equiv Φ r h₀ (Sum.inl a))) = indexed_count_weight h η r (indexed_scale_count η (1 / 20) r h₀ (Φ := Φ)) := by
    rw [dyadic_certificate_scale hh]; rfl
  rw [hst] at h1
  exact residue_condition_mono le_rfl (by nlinarith [Real.sqrt_nonneg ((Fintype.card (AdmissibleScale Φ (1 / 20) r × Fin (2 ^ h₀)) : ℝ) /
      Fintype.card (finite_family_type_1 Φ (1 / 20) r h₀ × Fin (r + 1)))]) h1

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
