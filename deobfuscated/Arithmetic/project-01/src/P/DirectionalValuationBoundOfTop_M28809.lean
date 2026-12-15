module
public import P.ValuationSpecializationOfInjective_M01602

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

theorem directional_valuation_bound_of_top (hT : dedekind_weight_condition_1) (hG : dedekind_local_condition_2) (hD : exists_integral_polynomial_value_multiple) : affine_function_field_condition := by
  intro hU L K _ _ _ _ g l E w R u D ev hl h_loc_20566 hu h_loc_19293 hfin hR exi_115 h_loc_14607 hstab
  obtain ⟨τ, h_loc_13545, h_loc_5363, h_diff_5⟩ := hT L K g l E w R u D ev hl h_loc_20566 hR exi_115 h_loc_14607 hstab
  have hR' : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R := fun c hc => (hR c hc).1
  have hlv : w.valuation L (l : L) < 1 := by
    simpa using (w.valuation_lt_one_iff_mem (l : 𝓞 L)).2 h_loc_20566
  have hlo_200 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h_loc_1640 : (l : L) ^ (E + 2) ≠ 0 := pow_ne_zero _ hlo_200
  let e : Fin g → (w.valuation L).integer := fun i => ⟨ev (u i), exi_115 _⟩
  let U : Fin g → R := fun i => u i - integer_to_subring R _ hR' (e i)
  let T : Fin g → K := fun i => ((u i : K) - algebraMap L K (ev (u i))) / (l : K) ^ (E + 2)
  have h_loc_4966 : (l : K) ^ (E + 2) = algebraMap L K ((l : L) ^ (E + 2)) := by simp
  have h_loc_24518 : T = fun i => ((u i : K) - algebraMap L K (ev (u i))) / algebraMap L K ((l : L) ^ (E + 2)) := by
    funext i
    exact congrArg (fun d => ((u i : K) - algebraMap L K (ev (u i))) / d) h_loc_4966
  have hUK : ∀ i, (U i : K) = algebraMap L K ((l : L) ^ (E + 2)) * T i := by
    intro i
    have : algebraMap L K ((l : L) ^ (E + 2)) ≠ 0 := (map_ne_zero _).2 h_loc_1640
    simp only [U, T, h_loc_4966]
    field_simp
    rfl
  have h_loc_15684 : ∀ i, τ (U i) = MvPowerSeries.C ((l : L) ^ (E + 2)) * MvPowerSeries.X i := by
    intro i
    have : integer_to_subring R _ hR' (e i) = ⟨algebraMap L K (ev (u i)), hR' _ (exi_115 _)⟩ := rfl
    simp only [U, map_sub, h_loc_5363, this, h_loc_13545 _ _ (exi_115 _)]
    ring
  have hε : ∀ Q, τ (MvPolynomial.eval₂Hom (integer_to_subring R _ hR') U Q) =
      (small_range_specialization ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype) : MvPowerSeries (Fin g) L) :=
    power_series_specialization R _ hR' U τ h_loc_13545 _ h_loc_15684
  have h_loc_477 : ∀ Q, (MvPolynomial.eval₂Hom (integer_to_subring R _ hR') U Q : K) =
      MvPolynomial.aeval T (small_range_specialization ((l : L) ^ (E + 2)) (Q.map (w.valuation L).integer.subtype)) :=
    coe_eval₂Hom R _ hR' U _ T hUK
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0 := fun r hr =>
    power_series_valuation_specialization w R hR' hD u e halg τ h_loc_1640 hε hr
  let ν := valuation_of_character_scale τ hlv h_diff_5 hG
  have hS : nonZeroDivisors R ≤ ν.supp.primeCompl := by
    intro s hs
    show s ∉ ν.supp
    rw [Valuation.mem_supp_iff]
    intro h0
    exact hinj s (nonZeroDivisors.ne_zero hs) ((power_series_bound_of_character_scale hlv (h_diff_5 s)).valuation_bound_zero_iff.1 h0)
  let h_loc_23724 := ν.extendToLocalization hS K
  have h_loc_18647 : ∀ r : R, h_loc_23724 (r : K) = power_series_valuation (w.valuation L) (τ r) := fun r =>
    ν.extendToLocalization_apply_map_apply hS K r
  have com_102 := valuation_algebra_map_1 w R τ h_loc_23724 h_loc_18647 hR' h_loc_13545
  have eval_weighted_homogeneous_smul_1 : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) =
      algebraMap L K ((l : L) ^ k) * MvPolynomial.aeval T P ∧
        τ z = MvPowerSeries.C ((l : L) ^ k) * (P : MvPowerSeries (Fin g) L) := by
    intro P
    obtain ⟨k₀, hk⟩ := exists_integral_specialization (w.valuation L) hlv h_loc_1640 P
    refine ⟨k₀, fun k hk' => ?_⟩
    obtain ⟨Q, hQ⟩ := hk k hk'
    refine ⟨MvPolynomial.eval₂Hom (integer_to_subring R _ hR') U Q, ?_, ?_⟩
    · rw [h_loc_477, hQ, map_mul, MvPolynomial.aeval_C]
    · rw [hε, hQ, MvPolynomial.coe_mul, MvPolynomial.coe_C]
  have h_loc_17349 := integrality_of_scaled_evaluations w R τ h_loc_23724 h_loc_18647 T hlo_200 com_102 eval_weighted_homogeneous_smul_1
  have hequiv := Valuation.isEquiv_valuation_valuationSubring h_loc_23724
  have h_loc_22049 : AlgebraicIndependent L T := by
    rw [h_loc_24518]
    exact algebraic_independent_affine hu _ h_loc_1640
  have hTfin : FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K := by
    rw [h_loc_24518, adjoin_affine_rescaling _ _ h_loc_1640]
    exact hfin
  have h_loc_5469 : valuation_extension_data_1 w T h_loc_23724.valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    constructor
    · intro h d
      rw [← MvPolynomial.coeff_coe]
      exact ((h_loc_17349 P).1 d).trans h
    · intro h
      obtain ⟨α, hα⟩ := (h_loc_17349 P).2
      rw [← hα, MvPolynomial.coeff_coe]
      exact h α
  have h_loc_7336 : ∀ x : K, ∃ c : L, h_loc_23724.valuationSubring.valuation x =
      h_loc_23724.valuationSubring.valuation (algebraMap L K c) := by
    intro x
    obtain ⟨c, hc⟩ := exists_base_element_of_equal_value w R τ h_loc_23724 h_loc_18647 hlv h_diff_5 hinj com_102 x
    exact ⟨c, hequiv.val_eq.1 hc⟩
  have hres : ∀ x ∈ h_loc_23724.valuationSubring, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ h_loc_23724.valuationSubring ∧
      q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
      h_loc_23724.valuationSubring.valuation (q.eval x) < 1 ∧
        h_loc_23724.valuationSubring.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    rw [Valuation.mem_valuationSubring_iff] at hx
    obtain ⟨B, A, b, hb, hB, hA, hlt⟩ :=
      valuation_specialization_of_injective w R τ h_loc_23724 h_loc_18647 hlv h_diff_5 hinj com_102 T h_loc_17349 hlo_200 eval_weighted_homogeneous_smul_1 hx
    have hvb : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    have h_le_7069 : algebraMap L K b ≠ 0 := (map_ne_zero _).2 hb
    let β := MvPolynomial.aeval T B / algebraMap L K b
    let α' := MvPolynomial.aeval T A / algebraMap L K b
    have hβ : h_loc_23724 β = 1 := by
      simp only [β, map_div₀, hB, com_102]
      exact div_self hvb
    have hα' : h_loc_23724 α' ≤ 1 := by
      simp only [α', map_div₀, com_102]
      exact (div_le_one₀ (zero_lt_iff.2 hvb)).2 hA
    have hmem : ∀ P, MvPolynomial.aeval T P / algebraMap L K b ∈ IntermediateField.adjoin L (Set.range T) :=
      fun P => div_mem (aeval_mem_intermediate_field T P) (IntermediateField.algebraMap_mem _ _)
    refine ⟨Polynomial.C β * Polynomial.X - Polynomial.C α', fun i => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [sub_zero]
        exact ⟨(Valuation.mem_valuationSubring_iff _ _).2 hβ.le, hmem B⟩
      · rw [zero_sub]
        exact ⟨neg_mem ((Valuation.mem_valuationSubring_iff _ _).2 hα'), neg_mem (hmem A)⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      apply (Valuation.isEquiv_iff_val_lt_one.1 hequiv).1
      have : β * x - α' = (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) / algebraMap L K b := by
        simp only [β, α']
        ring
      rw [this, map_div₀, com_102]
      exact (div_lt_one₀ (zero_lt_iff.2 hvb)).2 hlt
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_C]
      exact (Valuation.isEquiv_iff_val_eq_one.1 hequiv).1 hβ
  obtain ⟨O', -, h_loc_84⟩ := hU L K g w h_loc_23724.valuationSubring T h_loc_22049 hTfin h_loc_5469 h_loc_7336 hres
  exact ⟨O', h_loc_84⟩

end w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
