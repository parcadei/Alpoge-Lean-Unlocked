module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.ConfigurationMapNormalization_M39691
public import P.ExistsArithmeticThreshold_M40566
public import P.ResidueReindexBound_M45078
public import P.GaloisPowerSeriesBound_M56326
public import P.EncodingBoundsOfSmallRange_M23469
public import P.IntervalIndexUnique_M43692
public import P.CardSqLeScale_M17171
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisCompositum

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisActions

theorem witt_frame_weight_le (E : BlowupSequenceOpenCover L) {v : BlowupSequenceOpenCover.PrimeSumParameters_1 L} {s : ℝ} (hs : 0 < s)
    (wed_100 : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.frame_vanishing_and_independence v τ k μ : ℝ) ≤ s := by
  set v' : BlowupSequenceOpenCover.PrimeSumParameters_1 L := fun τ j d => E.A * v τ j d / s.toNNReal with hv'
  have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs
  have h1 : ∀ τ j d, v' τ j d ≤ 1 := by
    intro τ j d
    rw [hv', div_le_one hs', ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hs.le]
    exact wed_100 τ j d
  have h2 : (E.frame_vanishing_and_independence v' τ k μ : ℝ) ≤ 1 := by
    exact_mod_cast BlowupSequenceOpenCover.NumberFieldDistributions.NumberFieldMeasures_1.frame_weight_le_one E h1 τ k μ
  have h3 : (E.frame_vanishing_and_independence v' τ k μ : ℝ) = (E.A : ℝ) / s * (E.frame_vanishing_and_independence v τ k μ : ℝ) := by
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, hv']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.coe_toNNReal _ hs.le]
    ring
  rw [h3] at h2
  calc (E.A : ℝ) * (E.frame_vanishing_and_independence v τ k μ : ℝ) = s * ((E.A : ℝ) / s * (E.frame_vanishing_and_independence v τ k μ : ℝ)) := by
        field_simp
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
    _ = s := mul_one s

theorem normalized_action_compare (E : BlowupSequenceOpenCover L) {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {M : ℕ} (h0 : ∀ τ u, 0 ≤ f τ u)
    (hM : ∀ τ u, f τ u ≤ M) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ f τ j ≤ M := by
  unfold BlowupSequenceOpenCover.flat
  apply Nat.floor_le_of_le
  by_cases eva_108 : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j).Nonempty
  · obtain ⟨y, hy⟩ := eva_108
    have hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ, _, rfl⟩
      exact h0 _ _
    refine (csInf_le hb hy).trans ?_
    obtain ⟨μ, _, rfl⟩ := hy
    exact hM _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp eva_108, Real.sInf_empty]
    positivity

theorem flat_eq_zero_of_disjoint (E : BlowupSequenceOpenCover L) {a₀ : ℝ} {f g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hg0 : ∀ τ u, 0 ≤ g τ u)
    (hd : ∀ τ u, f τ u = 0 ∨ g τ u = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hf : E.flat a₀ f τ j ≠ 0) :
    E.flat a₀ g τ j = 0 := by
  unfold BlowupSequenceOpenCover.flat at hf ⊢
  have h1 : 1 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j) :=
    Nat.floor_pos.mp (Nat.pos_of_ne_zero hf)
  have eva_108 : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at h1
    norm_num at h1
  obtain ⟨_, μ₀, hμ₀, rfl⟩ := eva_108
  have eq_zero_of_rat_mul_integral : f τ (Real.log (a₀ / μ₀)) ≠ 0 := by
    intro h0
    have hle : sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j) ≤ f τ (Real.log (a₀ / μ₀)) := by
      by_cases hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.real_slice j)
      · exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
      · rw [Real.sInf_of_not_bddBelow hb, h0]
    rw [h0] at hle
    linarith
  have hg : g τ (Real.log (a₀ / μ₀)) = 0 := (hd τ _).resolve_left eq_zero_of_rat_mul_integral
  have hb : BddBelow ((fun μ => g τ (Real.log (a₀ / μ))) '' E.real_slice j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    exact hg0 _ _
  have hle : sInf ((fun μ => g τ (Real.log (a₀ / μ))) '' E.real_slice j) ≤ 0 := by
    rw [← hg]
    exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
  exact Nat.floor_of_nonpos hle

theorem relative_differential_data_half (E : BlowupSequenceOpenCover L) {m q : ℕ} (h : E.arithmetic_parameter_condition_1 m m q) : E.RelativeDifferentialPointData m (m / 2) q := by
  apply BlowupSequenceOpenCover.relative_differential_of_arithmetic (E := E)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans ?_ h2, h3⟩
  have hP : 1 ≤ E.P := le_trans (by norm_num) E.five_le_of_matrix_bound
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP (Nat.mul_div_le m 2))


theorem deg_101 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}
    (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (hx : 3 ≤ GeneratedFunctionAlgebra.x) (p : R.supp) (hp : p ∈ R.lie_102) :
    1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ∧ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ R.Z ∧ (GeneratedFunctionAlgebra.I : ℝ) ≤ R.Z ∧ ((p.1.1.P : ℕ) : ℝ) ≤ R.Z ∧ 0 < GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ∧
      GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 ∧
      (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) := by
  have hx0 : (0 : ℝ) < GeneratedFunctionAlgebra.x := by linarith
  have hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x := by linarith
  have int_109 : (100 : ℝ) ≤ R.Z := R.number_field_measure_eq
  have h_diff : (0 : ℝ) < R.Z := by linarith
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hq : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.base_prime.two_le
  have tan_101 : (0 : ℝ) < R.q₀ := by linarith
  have ha : 0 ≤ a := R.parameter_nonneg
  have h_loc_23255 : (R.q₀ : ℝ) ^ 3 * GeneratedFunctionAlgebra.x ^ (8 : ℕ) ≤ R.Z := by
    refine le_trans ?_ R.power_product_le_z
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_le_3716 : GeneratedFunctionAlgebra.x ^ (8 : ℕ) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) h_loc_23255
  have exh_100 : 0 < Real.log GeneratedFunctionAlgebra.x := Real.log_pos (by linarith)
  have h_le_6259 : Real.log GeneratedFunctionAlgebra.x ≤ GeneratedFunctionAlgebra.x := Real.log_le_self hx0.le
  have hm1 : 1 ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := Nat.ceil_pos.mpr (by positivity)
  have h_loc_23905 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := by exact_mod_cast hm1
  have h_loc_17294 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (8 : ℕ) := by
    have h1 : (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) < GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x ^ 2 := pow_le_pow_left₀ exh_100.le h_le_6259 2
    have h3 : GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2 ≤ GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 2 := mul_le_mul_of_nonneg_left h2 hx0.le
    have h5 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 3 := one_le_pow₀ hx1
    have abv_100 : (2 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ 5 := le_trans (by linarith) (le_self_pow₀ hx1 (by norm_num))
    have h_loc_9582 : GeneratedFunctionAlgebra.x ^ 3 * 2 ≤ GeneratedFunctionAlgebra.x ^ 3 * GeneratedFunctionAlgebra.x ^ 5 := mul_le_mul_of_nonneg_left abv_100 (by positivity)
    have h7 : GeneratedFunctionAlgebra.x ^ 8 = GeneratedFunctionAlgebra.x ^ 3 * GeneratedFunctionAlgebra.x ^ 5 := by ring
    have h_loc_102 : GeneratedFunctionAlgebra.x * GeneratedFunctionAlgebra.x ^ 2 = GeneratedFunctionAlgebra.x ^ 3 := by ring
    rw [h7]
    linarith
  have hPc : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.mp hp).2
  have h_loc_3991 : (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    rcases (R.mem_supp p.1).mp p.2 with h | h
    · exact h.2
    · exfalso
      have := R.q_le_initial_bound
      omega
  have h_loc_11658 : (5 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (R.pl p.1 p.2).five_le_of_matrix_bound
  have hP0 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by linarith
  have h_loc_4302 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h_loc_3991
    exact this.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hh : 0 < GeneratedFunctionAlgebra.h := lt_of_lt_of_le (by positivity) R.scale_pow_le_height
  have ha0 : 0 < GeneratedFunctionAlgebra.a₀ := mul_pos hh hx0
  have hβ : (R.L' p).g.β = GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 := (R.place_beta_eq p.1 p.2).trans R.β_eq
  have h_loc_12586 : GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 = GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have h_lt_239 : 0 < GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 := by rw [h_loc_12586]; exact div_pos (mul_pos (by linarith) ha0) hP0
  have hqm : (R.q₀ : ℝ) ^ 3 * GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left h_loc_17294 (by positivity)) h_loc_23255
  refine ⟨hm1, ?_, ?_, ?_, h_lt_239, ?_, ?_, ?_⟩
  · linarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (8 : ℕ)) hq3]
  · refine le_trans GeneratedFunctionAlgebra.mem_section_of_mem_ideal (le_trans ?_ R.power_product_le_z)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : a ≤ 4 * (a + 30))) ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3) (one_le_pow₀ hx1 : (1 : ℝ) ≤ GeneratedFunctionAlgebra.x ^ (8 : ℕ))]
  · have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z :=
      Real.coe_toNNReal _ (by rw [hβ]; exact mul_nonneg (div_nonneg ha0.le (by positivity)) h_diff.le)
    rw [hA, hβ, h_loc_12586, div_mul_eq_mul_div, div_le_div_iff₀ hP0 (by positivity)]
    have h1 : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ * (R.q₀ : ℝ) ^ 3 ≤ GeneratedFunctionAlgebra.a₀ * R.Z := by nlinarith
    have h2 : GeneratedFunctionAlgebra.a₀ * R.Z ≤ GeneratedFunctionAlgebra.a₀ * R.Z * ((p.1.1.P : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · rw [hβ, h_loc_12586, div_le_div_iff₀ (by positivity) hP0]
    have h1 : GeneratedFunctionAlgebra.a₀ * ((p.1.1.P : ℕ) : ℝ) ≤ GeneratedFunctionAlgebra.a₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_loc_4302 ha0.le
    have h3 : 0 ≤ GeneratedFunctionAlgebra.a₀ * (R.q₀ : ℝ) ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right h_loc_23905 h3]
  · have hr : GeneratedFunctionAlgebra.x ^ (-8 : ℝ) = (GeneratedFunctionAlgebra.x ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast GeneratedFunctionAlgebra.x 8
    rw [hr, hβ, h_loc_12586, pow_one]
    show GeneratedFunctionAlgebra.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z⁻¹ ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ / ((p.1.1.P : ℕ) : ℝ) * (GeneratedFunctionAlgebra.x ^ (8 : ℕ))⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((p.1.1.P : ℕ) : ℝ) * GeneratedFunctionAlgebra.x ^ (8 : ℕ) ≤ (R.q₀ : ℝ) ^ 3 * R.Z :=
      mul_le_mul h_loc_4302 h_le_3716 (by positivity) (by positivity)
    have h2 : GeneratedFunctionAlgebra.a₀ * (((p.1.1.P : ℕ) : ℝ) * GeneratedFunctionAlgebra.x ^ (8 : ℕ)) ≤ GeneratedFunctionAlgebra.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) :=
      mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : 0 ≤ GeneratedFunctionAlgebra.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) := by positivity
    nlinarith

end GaloisActions

theorem auxiliary_parameter_estimate_of_galois (hH : com_125.Field.Quantitative_1.galois_field_measure_condition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_arg_5990 : ℕ, c₀ ≤ h_arg_5990 → ∀ (eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B) (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1), x₀ ≤ GeneratedFunctionAlgebra.x →
    ∀ v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L, (∀ p b, (R.L' p).witt_root_prime_sum_condition GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) (v p b)) →
    ∀ (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q'), R.padic_coordinate_compatibility X SiegelGeometryCoreHypotheses →
      ∀ p ∈ R.lie_102,
        (R.equivariant_residue_model p.1).b (R.padic_family_element X ⊞₂ R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) ≤
            ∑ b, ((R.L' p).A : ℝ) * galois_weight_bound_2 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) + GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * R.log_q_card_factor +
              (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ∧
          GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * R.log_q_card_factor - (GeneratedFunctionAlgebra.I + 1) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) ≤
            (R.equivariant_residue_model p.1).b (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxiliaryParameterBounds.configuration_map_normalization (L := L) β₀ A a K₀ Q cH
  obtain ⟨extension_set_of_finset, hL⟩ := GaloisMatrix.exists_arithmetic_threshold hH β₀ A a K₀ Q cH
  obtain ⟨k', tot_100, hC⟩ := BlowupSequenceOpenCover.residue_reindex_bound hH 9 1
  obtain ⟨h_loc_11205, hU⟩ := BlowupSequenceOpenCover.galois_power_series_bound hH k'
  refine ⟨max (max cF extension_set_of_finset) (max tot_100 h_loc_11205), fun h_arg_5990 hc eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B => ?_⟩
  have hcF : cF ≤ h_arg_5990 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have extension_size_le : extension_set_of_finset ≤ h_arg_5990 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_loc_19548 : tot_100 ≤ h_arg_5990 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hcU : h_loc_11205 ≤ h_arg_5990 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨x₁, hx₁⟩ := hF h_arg_5990 hcF eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  obtain ⟨x₂, hx₂⟩ := hL h_arg_5990 extension_size_le eq_zero_of_forall_lie_eq_zero primitiveElementConstant_1 c B
  refine ⟨max (max x₁ x₂) 3, fun GeneratedFunctionAlgebra R hx v wed_100 X SiegelGeometryCoreHypotheses h_le_664 p hp => ?_⟩
  have hx1 : x₁ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ GeneratedFunctionAlgebra.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ GeneratedFunctionAlgebra.x := le_trans (le_max_right _ _) hx
  obtain ⟨exists_chain_preimage, h_mem_439, -, -, hadm, h_loc_13090, h_loc_6172, -, -, hdi_100, hcard, h_loc_12374⟩ := hx₁ GeneratedFunctionAlgebra R hx1
  have hflatten := hx₂ GeneratedFunctionAlgebra R hx2 v wed_100 X SiegelGeometryCoreHypotheses h_le_664 p hp
  obtain ⟨hm1, h_loc_17113, h_loc_2342, h_loc_3635, h_loc_12586, hsA, h_loc_19268, hlo_101⟩ := GaloisActions.deg_101 R hx3 p hp
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  have int_109 : (100 : ℝ) ≤ R.Z := R.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ R.Z := by linarith
  have h_loc_11658 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).five_le_of_matrix_bound
  have h_le_468 : 0 < (R.L' p).Υ := pow_pos (by omega) _
  have hmn : GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ (R.L' p).sc.n := by
    show GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ≤ R.sc'.n
    rw [R.n'_eq]
    exact Nat.cast_le.mp (h_loc_17113.trans (Nat.le_ceil _))
  have hr : ((GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (h_loc_17113.trans (le_self_pow₀ map_zeta_ratio (by norm_num)))
  have h_le_4702 : R.q' ≤ (R.L' p).top := le_trans (Nat.le_mul_of_pos_right _ h_le_468) (h_loc_6172 p).2.2.1
  have h_le_4804 : Real.log R.q' ≤ 2 * R.Z ^ 6 := by
    have h_ne_zero_1227 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
    have h1 : Real.log R.q' ≤ Real.log ((R.L' p).top : ℝ) :=
      Real.log_le_log h_ne_zero_1227 (by exact_mod_cast h_le_4702)
    have h2 : Real.log ((R.L' p).top : ℝ) = (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) := by
      show Real.log (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
      push_cast
      rw [Real.log_pow]
    have h3 : (⌈R.Z ^ 5⌉₊ : ℝ) ≤ 2 * R.Z ^ 5 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ R.Z ^ 5)
      have : (1 : ℝ) ≤ R.Z ^ 5 := one_le_pow₀ map_zeta_ratio
      linarith
    have hP1 : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (le_trans (by norm_num) h_loc_11658)
    have h4 : Real.log ((R.L' p).P : ℝ) ≤ R.Z := (Real.log_le_self (by positivity)).trans h_loc_3635
    have h5 := mul_le_mul h3 h4 (Real.log_nonneg hP1) (by positivity)
    have abv_100 : 2 * R.Z ^ 5 * R.Z = 2 * R.Z ^ 6 := by ring
    linarith
  have h_loc_1951 : GeneratedFunctionAlgebra.q * (R.L' p).Υ ≤ (R.L' p).top := by
    have h1 := (h_loc_6172 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      show Real.exp (R.Z ^ 2) ≤ (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ)
      push_cast
      have e1 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ map_zeta_ratio (by norm_num)).trans (Nat.le_ceil _)
      have e2 : Real.exp 1 ≤ ((R.L' p).P : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast h_loc_11658
        linarith
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.mpr e1
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le e2 _
    exact_mod_cast h1.trans h2
  have h_le_7623 : (R.L' p).galois_weight_bound_3 (Fin GeneratedFunctionAlgebra.I) R.q' ≤ (R.L' p).Z ^ 9 := by
    unfold BlowupSequenceOpenCover.galois_weight_bound_3
    rw [Fintype.card_fin]
    have hd : (Fintype.card (R.L' p).w.D : ℝ) ≤ R.Z := BlowupSequenceOpenCover.PlaceFamily.FinitePlaceMeasure.card_sq_le_scale (R.L' p)
    have hlq : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 : (GeneratedFunctionAlgebra.I : ℝ) * Fintype.card (R.L' p).w.D ≤ R.Z * R.Z :=
      mul_le_mul h_loc_2342 hd (by positivity) (by positivity)
    have h2 := mul_le_mul h1 h_le_4804 hlq (by positivity)
    have h3 : R.Z * R.Z * (2 * R.Z ^ 6) = 2 * R.Z ^ 8 := by ring
    have h4 : R.Z ^ 9 = R.Z * R.Z ^ 8 := by ring
    have h5 : 2 * R.Z ^ 8 ≤ R.Z * R.Z ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    show (GeneratedFunctionAlgebra.I : ℝ) * Fintype.card (R.L' p).w.D * Real.log R.q' ≤ R.Z ^ 9
    linarith
  have hframe : (R.L' p).galois_coordinate_compatibility_1 9 R.differential_coordinate_index GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q R.q' X SiegelGeometryCoreHypotheses := by
    refine ⟨hm1, h_loc_17113, h_le_664, ?_, ?_, ?_, h_le_7623, hadm, h_loc_13090, hdi_100, h_loc_1951, (h_loc_6172 p).2.2.1⟩
    · rw [Fintype.card_fin]
      exact h_loc_2342.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
    · exact hcard.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
    · exact h_loc_12374.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
  have h_mem_1067 : ∀ b, galois_weight_type.power_series_evaluation_condition (R.L' p).g GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) := fun b => (wed_100 p b).2.2.2.1
  have h_loc_23210 : ∀ b, (R.L' p).galois_weight_bound_1 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).frame_vanishing_and_independence (v p b)) := by
    intro b
    obtain ⟨f, hf1, hf2, h_loc_17662⟩ := (wed_100 p b).2.2.2.2
    exact hU (R.L' p) (BlowupSequenceOpenCover.AffineRelationSystem.mono hcU (R.local_affine_relations p.1 p.2)) GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) (v p b) f hm1 h_loc_17113 hmn hr
      hf1 (wed_100 p b).2.2.2.1 hf2 h_loc_17662
  have h_mem_365 : ∀ b τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).frame_vanishing_and_independence (v p b) τ j μ : ℝ) ≤ GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 :=
    fun b τ j μ => GaloisActions.witt_frame_weight_le _ h_loc_12586 (wed_100 p b).2.2.1 τ j μ
  have h_le_4051 : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (exists_chain_preimage p (R.differential_coordinate_index k)).nonneg ⟨k, rfl⟩ τ u
  have h_le_7875 : ∀ k τ u, R.S k τ u ≤ (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : ℝ) / 2 := by
    intro k τ u
    have hsum := h_mem_439 p (R.differential_coordinate_index k) τ u
    have combine_arithmetic_bounds : k ∈ Finset.univ.filter (fun k' => R.differential_coordinate_index k' = R.differential_coordinate_index k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnn : ∀ i : ℕ, ∀ k' ∈ Finset.univ.filter (fun k' => R.differential_coordinate_index k' = R.differential_coordinate_index k),
        0 ≤ R.S k' ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)) :=
      fun i k' hk' => (exists_chain_preimage p (R.differential_coordinate_index k)).nonneg ⟨k', (Finset.mem_filter.mp hk').2⟩ _ _
    have h1 := Finset.single_le_sum
      (f := fun k' => R.S k' ((R.L' p).DifferentialGeneratingSystem ^ (0 : ℕ) * τ) (u + ((0 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (hnn 0) combine_arithmetic_bounds
    have h2 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.differential_coordinate_index k' = R.differential_coordinate_index k),
        R.S k' ((R.L' p).DifferentialGeneratingSystem ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (fun i _ => Finset.sum_nonneg (hnn i))
      (Finset.mem_range.mpr (Nat.succ_pos _) : 0 ∈ Finset.range ((R.L' p).preserves_product_and_polynomial + 1))
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1 h2
    linarith
  have h_le_7658 : ∀ k τ j, (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible := fun k τ j =>
    GaloisActions.normalized_action_compare _ (h_le_4051 k)
      (fun τ u => (h_le_7875 k τ u).trans (by linarith [(Nat.cast_nonneg GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible : (0 : ℝ) ≤ GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible)])) τ j
  have hfdisj : ∀ k k', k ≠ k' → R.differential_coordinate_index k = R.differential_coordinate_index k' → ∀ τ j,
      (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j ≠ 0 → (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k') τ j = 0 :=
    fun k k' eva_108 hb τ j hf => GaloisActions.flat_eq_zero_of_disjoint _ (h_le_4051 k')
      (fun τ u => (exists_chain_preimage p (R.differential_coordinate_index k)).disjoint_span_image_1 ⟨k, rfl⟩ ⟨k', hb.symm⟩ τ u
        (fun h => eva_108 (congrArg Subtype.val h))) τ j hf
  have hlo_102 := hC (R.L' p) (BlowupSequenceOpenCover.AffineRelationSystem.mono h_loc_19548 (R.local_affine_relations p.1 p.2)) R.differential_coordinate_index GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible GeneratedFunctionAlgebra.q R.q' X SiegelGeometryCoreHypotheses hframe
    (GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible / 2) (fun b => (R.L' p).frame_vanishing_and_independence (v p b)) (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1) h_mem_1067 h_loc_23210
    (GaloisActions.relative_differential_data_half _ (h_loc_6172 p).1) (h_loc_6172 p).2.1 hr h_mem_365 hsA h_loc_19268
    (fun k => (R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k)) h_le_7658 hfdisj
  have hI0 : 0 ≤ (GeneratedFunctionAlgebra.I : ℝ) * GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * GeneratedFunctionAlgebra.x ^ (-8 : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_loc_12586.le) (Real.rpow_nonneg (by linarith) _)
  refine ⟨?_, ?_⟩
  · have exists_root_action_scalar : (R.equivariant_residue_model p.1).b
        ((haveI := GeneratedFunctionAlgebra.modulus_ne_zero
          prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 ((R.L' p).exists_multiple_of_eigenvalue_mem ((R.L' p).flat GeneratedFunctionAlgebra.a₀ (R.S k))) GeneratedFunctionAlgebra.q (X k)) ⊞₂
          R.differential_coordinate_value X SiegelGeometryCoreHypotheses)
        ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) ≤
        ∑ b, ((R.L' p).A : ℝ) * galois_weight_bound_2 GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible ((R.L' p).frame_vanishing_and_independence (v p b)) + GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * R.log_q_card_factor +
          (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ := hlo_102.1
    linarith
  · have grading_compatibility_of_conjugation : GeneratedFunctionAlgebra.eventual_branched_fiber_bound p.1 * R.log_q_card_factor - (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤
        (R.equivariant_residue_model p.1).b (R.differential_coordinate_value X SiegelGeometryCoreHypotheses) ((R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses)) := hlo_102.2
    linarith

end ExtendedRiemannHypothesis_1.GaloisCompositum

end
