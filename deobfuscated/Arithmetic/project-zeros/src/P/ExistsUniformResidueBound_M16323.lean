module
public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularLogCardinality

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem entropy_le_log_card_4 {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (h : Loc Z) :
    H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_finite_restriction hI]
  exact complex_function_condition_2.entropy_le_log_card_of_loc _

theorem card_symmetric_integer_interval_le (valuation_range : ℝ) :
    ((Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋).card : ℝ) ≤ 2 * max valuation_range 0 + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 ⌊valuation_range⌋ with hF | hF
  · have e : (((⌊valuation_range⌋ + 1 - -⌊valuation_range⌋).toNat : ℕ) : ℤ) = 2 * ⌊valuation_range⌋ + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e' : (((⌊valuation_range⌋ + 1 - -⌊valuation_range⌋).toNat : ℕ) : ℝ) = 2 * (⌊valuation_range⌋ : ℝ) + 1 := by
      rw [← Int.cast_natCast, e]; push_cast; ring
    rw [e']
    have h1 := Int.floor_le valuation_range
    have h2 := le_max_left valuation_range 0
    linarith
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    simp only [Nat.cast_zero]
    have := le_max_right valuation_range 0
    linarith

theorem log_valuation_range_le (valuation_range Θ : ℝ) (exh_100 : Real.log valuation_range ≤ Θ ^ 2) :
    Real.log (2 * max valuation_range 0 + 1) ≤ Θ ^ 2 + 2 := by
  have hΘ := sq_nonneg Θ
  rcases le_or_gt valuation_range 1 with h1 | h1
  · have h0 := le_max_right valuation_range 0
    have hpos : 0 < 2 * max valuation_range 0 + 1 := by linarith
    have hle : max valuation_range 0 ≤ 1 := max_le h1 zero_le_one
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hm : max valuation_range 0 = valuation_range := max_eq_left (by linarith)
    rw [hm]
    have hlo_118 : 0 < valuation_range := by linarith
    have h3 : 2 * valuation_range + 1 ≤ 3 * valuation_range := by linarith
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    calc Real.log (2 * valuation_range + 1) ≤ Real.log (3 * valuation_range) := Real.log_le_log (by linarith) h3
      _ = Real.log 3 + Real.log valuation_range := Real.log_mul (by norm_num) hlo_118.ne'
      _ ≤ Θ ^ 2 + 2 := by linarith

theorem card_equivariant_domain_map_le {κ m N : ℕ} [NeZero N] (𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ))
    (hinj : Function.Injective (domain_weight_vector 𝓔 N)) (valuation_range : ℝ) (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) :
    Fintype.card (EquivariantDomainMap 𝓔 N) ≤ (Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋).card ^ (κ * (m + 1)) := by
  classical
  have hmem : ∀ x α, domain_weight_vector 𝓔 N x α ∈ Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋ := by
    intro x α
    have h := abs_le.mp (hR x α)
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-domain_weight_vector 𝓔 N x α : ℤ) : ℝ) ≤ valuation_range := by push_cast; linarith [h.1]
      have := Int.le_floor.mpr h'
      omega
    · exact Int.le_floor.mpr h.2
  let g : EquivariantDomainMap 𝓔 N → (NormalizedWeightCoordinates κ m → ↥(Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋)) := fun x α => ⟨domain_weight_vector 𝓔 N x α, hmem x α⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  calc Fintype.card (EquivariantDomainMap 𝓔 N) ≤ Fintype.card (NormalizedWeightCoordinates κ m → ↥(Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋)) :=
        Fintype.card_le_of_injective g hg
    _ = (Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋).card ^ (κ * (m + 1)) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem exists_uniform_residue_bound : ∃ c : ℕ, ∀ (C : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0)
    (i₀ kl linear_approximation_filter : ℕ), CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ Z : characteristic_locus → EquivariantDomainMap 𝓔 N, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) ∧
      (∀ Z : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) := by
  refine ⟨18000, ?_⟩
  intro C sc g ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range hR exh_100 Q _ hQ
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have hT : Θ ^ 18000 ≤ sc.T := hS.theta_pow_le_scale
  have adj_101 : 0 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ ((1 : ℝ) / 9000) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h_le_5124 : Θ ^ 2 ≤ u := by
    have h1 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) = Θ ^ 2 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have h2 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) ≤ sc.T ^ (((9000 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity)
        (by calc (Θ ^ 2) ^ (9000 : ℕ) = Θ ^ 18000 := by ring
              _ ≤ sc.T := hT) (by positivity)
    rw [h1] at h2
    rw [hu]
    convert h2 using 2
    norm_num
  have hu1 : 1 ≤ u := le_trans (by nlinarith) h_le_5124
  have h_loc_6050 : sc.T ^ (1 / 900 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
  have h_loc_21473 : sc.T ^ (1 / 1000 : ℝ) = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
  have hK : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ * (Θ + 1) := by
    push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.index_le_radius) hS.r_le
    exact mul_le_mul hS.kappa_le_theta (by linarith) (by positivity) (by linarith)
  refine ⟨fun Z int_109 => ?_, fun Z int_109 => ?_⟩
  · refine (entropy_le_log_card_4 int_109).trans ?_
    rw [h_loc_6050]
    have hB := card_symmetric_integer_interval_le valuation_range
    have hc := card_equivariant_domain_map_le 𝓔 hinj valuation_range hR
    have hle_127 := log_valuation_range_le valuation_range Θ exh_100
    have h_le_8205 : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (EquivariantDomainMap 𝓔 N)) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have hcR : (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ) ≤ (2 * max valuation_range 0 + 1) ^ (κ * (m + 1)) := by
          calc (Fintype.card (EquivariantDomainMap 𝓔 N) : ℝ)
              ≤ (((Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋).card ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
            _ = ((Finset.Icc (-⌊valuation_range⌋) ⌊valuation_range⌋).card : ℝ) ^ (κ * (m + 1)) := by push_cast; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _
        calc Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ Real.log ((2 * max valuation_range 0 + 1) ^ (κ * (m + 1))) :=
              Real.log_le_log (by exact_mod_cast h0) hcR
          _ = ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * max valuation_range 0 + 1) := Real.log_pow _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hle_127 (by positivity)
    have ha : Θ + 1 ≤ Θ ^ 2 := by nlinarith
    have hb : Θ ^ 2 + 2 ≤ Θ ^ 3 := by nlinarith
    calc Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := h_le_8205
      _ ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ * Θ ^ 2 * Θ ^ 3 := by gcongr
      _ = (Θ ^ 2) ^ 3 := by ring
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) h_le_5124 3
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  · refine (entropy_le_log_card_4 int_109).trans ?_
    rw [h_loc_6050]
    have hcard : (Fintype.card (has_bounded_valuation_representation (κ := κ) Q) : ℝ) = ∏ α : NormalizedWeightCoordinates κ m, (Q α.2 : ℝ) := by
      rw [Fintype.card_pi]; push_cast; simp only [ZMod.card]
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h_le_6657 : 0 ≤ u ^ 9 := pow_nonneg hu0 9
    have hsum : ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (NormalizedWeightCoordinates κ m)) (fun α => Real.log (Q α.2))
        (u ^ 9 / 2) (fun α _ => by have := hQ α.2; rwa [h_loc_21473] at this)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at this
      exact_mod_cast this
    have h_le_5806 : 0 ≤ Θ - 1 := by linarith
    have h_le_3767 : 0 ≤ Θ := by linarith
    calc _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := hsum
      _ ≤ Θ * (Θ + 1) * (u ^ 9 / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ ^ 2 * u ^ 9 := by nlinarith [mul_nonneg (mul_nonneg h_le_6657 h_le_3767) h_le_5806]
      _ ≤ u * u ^ 9 := mul_le_mul_of_nonneg_right h_le_5124 h_le_6657
      _ = u ^ 10 := by ring

end ExtendedRiemannHypothesis_1.Filter.ModularLogCardinality
