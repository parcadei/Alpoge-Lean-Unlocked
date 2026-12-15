import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace number_field_extension_valuation_condition

theorem empty_system_iff_regular {L K : Type} [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
    {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm_1 L K p m) :
    (GradedEquationFamily.empty X).plane_parametrization_condition O ω ↔ IsRegularOn_1 L p m (O : Set K) ω := by
  classical
  constructor
  · rintro ⟨t, c, z, scaled_pair_sum, outside_exceptional_primes, hc, rfl⟩
    have hnone : ∀ a e i, scaled_pair_sum a e i = none := fun a e i => by
      rcases scaled_pair_sum a e i with _ | j
      · rfl
      · exact j.elim0
    have hz : ∀ a e i, O.valuation (z a e i) = 1 := fun a e i => by
      have h := outside_exceptional_primes a e i
      rw [hnone] at h
      exact h
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a => by
      have h := hc a
      simpa [hnone, GradedEquationFamily.empty] using h
    refine ⟨t, fun a => c a / ∏ e, ∏ i, z a e i, z, fun a => ?_, fun a e i => ?_, rfl⟩
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff]
      simp [map_div₀, map_prod, hz, hc']
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff, hz]
  · rintro ⟨t, c, z, hc, hz, rfl⟩
    let z' : Fin t → Fin m → Fin p → K := fun a e i =>
      if O.valuation (z a e i) = 1 then z a e i else 1 + z a e i
    have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
      intro a e i
      simp only [z']
      split_ifs with h
      · exact h
      · have hle : O.valuation (z a e i) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 (hz a e i)
        exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne hle h)
    have hD : ∀ a e, wedgeD_1 L p (z' a e) = wedgeD_1 L p (z a e) := by
      intro a e
      unfold wedgeD_1
      congr 1
      funext i
      simp only [z']
      split_ifs <;> simp
    have eva_108 : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
      intro a
      refine Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have h1 := hz' a e i
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a =>
      (ValuationSubring.valuation_le_one_iff _ _).2 (hc a)
    refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, fun a e i => hz' a e i,
      fun a => ?_, ?_⟩
    · simp [GradedEquationFamily.empty, map_mul, map_prod, hz', hc']
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_div_assoc, div_self (eva_108 a), mul_one]
      simp only [hD]

theorem valuation_weight_empty {L K : Type} [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) :
    valuation_subring_weight (GradedEquationFamily.empty X) = 1 := by
  funext O
  simp [valuation_subring_weight, GradedEquationFamily.empty]

theorem prime_condition_empty_family (hP : parameter_size_condition_1) {L K : Type} [Field L] [CharZero L] [Field K]
    [Algebra L K] (X : ProjectiveImageCriterion L K) (n : ℕ) (hn : HasTrdeg_1 L K n) (hX : projective_image_condition X) :
    indexed_number_field_valuation_condition (GradedEquationFamily.empty X) n := by
  refine ⟨hn, hX, fun j => j.elim0, fun b q hq => ?_⟩
  obtain ⟨z, hz⟩ := hP L K X n b q hn hX hq
  exact ⟨z, fun j => j.elim0, ⟨hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem projective_image_intermediate_field_criterion (h_mem_2040 : valued_field_comparison_1) (hP : parameter_size_condition_1) (hT : derivation_intermediate_valuation_condition)
    (h_loc_16392 : relative_place_bound) (h_loc_20356 : derivation_det_integral_valuation_condition) (h_loc_22298 : valuation_condition_iff_differential_coordinates) {L K : Type} [Field L]
    [CharZero L] [Field K] [Algebra L K] (X₀ : ProjectiveImageCriterion L K) (E : IntermediateField L K)
    (hE : intermediate_field_ramification_condition E) :
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios_1 L p m (fun i => exists_joint_modular_model L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
        (∀ a : L, algebraMap L K a ∈ O) → IsRegularOn_1 L p m (O : Set K) (exists_joint_modular_model L m τ (f i)) := by
  obtain ⟨X, hX, -⟩ := h_mem_2040 L K X₀
  obtain ⟨n, hn⟩ := hT L K ⟨X₀⟩
  have h_loc_7251 := prime_condition_empty_family hP X n hn hX
  have hB := h_loc_16392 L K X E hE
  obtain ⟨h_loc_3361, p, -, h_loc_16582, -⟩ := id hB
  obtain ⟨m, τ, f, h_mem_1883⟩ := ((h_loc_22298 L K X (GradedEquationFamily.empty X) n h_loc_7251).2 E p h_loc_3361 h_loc_16582).1 hB
  have hF := (h_loc_20356 L K X (GradedEquationFamily.empty X) n p m _ _ h_loc_7251).1 h_mem_1883
  exact ⟨p, m, _, _, hF.1, hF.2.1, fun i O hO => (empty_system_iff_regular X O _).1 (hF.2.2 i O hO)⟩

theorem independent_ratios_extension (hR : independent_ratios_iff_of_scalar_extension) (h_loc_12843 : pluriform_measure_transfer) (automorphic_norm_condition_holds : relative_polynomial)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X₀ : ProjectiveImageCriterion L K) (p m : ℕ)
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hp : 0 < p)
    (hind : IndependentRatios_1 L p m (fun i => exists_joint_modular_model L m τ (f i)))
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
      IsRegularOn_1 L p m (O : Set K) (exists_joint_modular_model L m τ (f i))) :
    ∃ E : IntermediateField L K, intermediate_field_condition_14 E ∧ intermediate_field_ramification_condition E := by
  have hlo_133 : ∀ X : ProjectiveImageCriterion L K, (GradedEquationFamily.empty X).projective_tuple_condition_1 m τ f := fun X =>
    ⟨hp, hind, fun i O hO => (empty_system_iff_regular X O _).2 (hreg i O hO)⟩
  obtain ⟨E, τ₀, f₀, h_loc_3361, hconn, hbasis, hτ, hf⟩ := automorphic_norm_condition_holds L K X₀ (GradedEquationFamily.empty X₀) p m τ f (hlo_133 X₀)
  have e1 : (fun a => (τ₀ a : K)) = τ := funext hτ
  have e2 : (fun i => (f₀ i : K)) = f := funext hf
  refine ⟨E, hconn, h_loc_3361, p, hp, ⟨τ₀, hbasis⟩, fun X' Y _ _ _ =>
    ⟨m, fun i => exists_joint_modular_model L m τ₀ (f₀ i), ?_, fun i => ?_⟩⟩
  · refine (hR L K E p m τ₀ f₀ hbasis.1).2 ?_
    have spe_100 : (fun i => exists_joint_modular_model L m (fun a => (τ₀ a : K)) (f₀ i : K)) =
        fun i => exists_joint_modular_model L m τ (f i) := by
      funext i
      rw [e1, hf]
    rw [spe_100]
    exact hind
  · have hF : (GradedEquationFamily.empty X').projective_tuple_condition_1 m (fun a => (τ₀ a : K)) (fun i => (f₀ i : K)) := by
      rw [e1, e2]
      exact hlo_133 X'
    have h := h_loc_12843 L K X' (GradedEquationFamily.empty X') p m E Y τ₀ f₀ ⟨τ₀, hbasis⟩ hF i
    rw [valuation_weight_empty] at h
    exact h

end number_field_extension_valuation_condition

open number_field_extension_valuation_condition in
theorem number_field_extension_valuation_condition : number_field_extension_condition_25 := by
  intro h_mem_2040 hP hT hR h_loc_12843 automorphic_norm_condition_holds h_loc_16392 h_loc_20356 h_loc_22298 L K _ _ _ _ eva_108
  obtain ⟨X₀⟩ := eva_108
  have hA := fun E hE => projective_image_intermediate_field_criterion h_mem_2040 hP hT h_loc_16392 h_loc_20356 h_loc_22298 X₀ E hE
  have hB := fun p m τ f hp hind hreg => independent_ratios_extension hR h_loc_12843 automorphic_norm_condition_holds X₀ p m τ f hp hind hreg
  refine ⟨⟨fun hs hF => ?_, fun h_loc_12245 E _ hg => h_loc_12245 (hA E hg)⟩, ⟨fun hs E hg => ?_, fun h E _ => h E⟩⟩
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hF
    obtain ⟨E, hc, hg⟩ := hB p m τ f hp hind hreg
    exact hs E hc hg
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hA E hg
    obtain ⟨E', hc, hg'⟩ := hB p m τ f hp hind hreg
    exact hs E' hc hg'

end w_arith.ValuedFieldExtensions_1
