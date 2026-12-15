import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace valued_number_field_subextension

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem chart_ring_le_valuation_ring (X : ProjectiveImageCriterion L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) {y : K}
    (hy : y ∈ X.exists_chart_for_parameter_fiber b) : y ∈ X.localRing_1 b q :=
  ⟨1, Ideal.one_notMem q.asIdeal, by simpa using hy⟩

theorem differential_point_configuration_trans {X Y Z : ProjectiveImageCriterion L K} (h1 : DifferentialPointConfiguration X Y) (h2 : DifferentialPointConfiguration Y Z) : DifferentialPointConfiguration X Z := by
  intro b
  obtain ⟨evr_100, hb1⟩ := h1 b
  obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := h2 evr_100
  exact ⟨exi_122, analytic_polynomial_condition_of_special_linear.trans hb1⟩

def localize_subalgebra_at_prime (A : Subalgebra L K) (Q : Ideal A) [hQ : Q.IsPrime] : Subalgebra L K where
  carrier := {y | ∃ s : A, s ∉ Q ∧ (s : K) * y ∈ A}
  mul_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, h_loc_7232⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.mul_mem hsy h_loc_7232
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, h_loc_7232⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.add_mem (A.mul_mem t.2 hsy) (A.mul_mem s.2 h_loc_7232)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' r := ⟨1, Ideal.one_notMem Q, by simp⟩
  one_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩
  zero_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩

def toPol_101 (A : Subalgebra L K) (O : ValuationSubring K) (hA : ∀ a ∈ A, a ∈ O) : A →+* O where
  toFun a := ⟨a, hA a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem valuation_of_nonzero_constant_coeff (O : ValuationSubring K) {z : K} (h_loc_8439 : z ≠ 0) (hz : z ∈ O)
    (hz' : z⁻¹ ∈ O) :
    O.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨z⁻¹, hz'⟩, Subtype.ext (by simp [mul_inv_cancel₀ h_loc_8439])⟩
  exact (O.valuation_eq_one_iff _).1 hu

theorem projective_valuation_condition_transfer (hC : valuation_tuple_compatibility) (X X' : ProjectiveImageCriterion L K) (h_loc_12064 : DifferentialPointConfiguration X' X) (O : ValuationSubring K)
    (hO : projective_image_valuation_subring_condition X O) : projective_image_valuation_subring_condition X' O := by
  obtain ⟨eva_108, b, q, h_le_3431⟩ := hO
  have hmem : ∀ y, y ∈ O ↔ y ∈ X.localRing_1 b q := fun y => by
    rw [← SetLike.mem_coe, h_le_3431]
  have h_loc_84 : ∀ y ∈ X.exists_chart_for_parameter_fiber b, y ∈ O := fun y hy => (hmem y).2 (chart_ring_le_valuation_ring X b q hy)
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h_loc_84 _ (Subalgebra.algebraMap_mem _ a)
  obtain ⟨b', q', -, hq'⟩ := hC L K X' O hL
  have hA : ∀ y ∈ X'.exists_chart_for_parameter_fiber b', y ∈ O := fun y hy => hq' (chart_ring_le_valuation_ring X' b' q' hy)
  obtain ⟨exi_122, analytic_polynomial_condition_of_special_linear⟩ := h_loc_12064 b'
  let P : PrimeSpectrum (X'.exists_chart_for_parameter_fiber b') :=
    ⟨Ideal.comap (toPol_101 _ O hA) (IsLocalRing.maximalIdeal O), inferInstance⟩
  have hP : ∀ a : X'.exists_chart_for_parameter_fiber b', a ∈ P.asIdeal ↔ O.valuation (a : K) < 1 := fun a =>
    O.valuation_lt_one_iff (toPol_101 _ O hA a)
  have h_mem_1051 : ∀ a : X'.exists_chart_for_parameter_fiber b', a ∉ P.asIdeal → O.valuation (a : K) = 1 := fun a ha =>
    le_antisymm (O.valuation_le_one (toPol_101 _ O hA a)) (not_lt.1 fun h => ha ((hP a).2 h))
  let S := localize_subalgebra_at_prime (X'.exists_chart_for_parameter_fiber b') P.asIdeal
  have hSA : ∀ y ∈ X'.exists_chart_for_parameter_fiber b', y ∈ S := fun y hy =>
    ⟨1, Ideal.one_notMem _, by simpa using hy⟩
  have h_mem_1862 : ∀ y ∈ S, O.valuation y = 1 → y⁻¹ ∈ S := by
    rintro y ⟨t, ht, h_loc_18247⟩ hy
    refine ⟨⟨_, h_loc_18247⟩, fun h => ?_, ?_⟩
    · have h1 := (hP _).1 h
      simp only [map_mul, h_mem_1051 t ht, hy, one_mul, lt_self_iff_false] at h1
    · have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
      simp [mul_assoc, mul_inv_cancel₀ hy0]
  have hx0 : ∀ i, X.x i ≠ 0 := X.x_ne
  have h_le_6741 : X.exists_chart_for_parameter_fiber b ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have hi : X.x i / X.x exi_122 ∈ X'.exists_chart_for_parameter_fiber b' := analytic_polynomial_condition_of_special_linear (Algebra.subset_adjoin ⟨i, rfl⟩)
    have h_ne_zero_1195 : X.x b / X.x exi_122 ∈ X'.exists_chart_for_parameter_fiber b' := analytic_polynomial_condition_of_special_linear (Algebra.subset_adjoin ⟨b, rfl⟩)
    have wed_100 : O.valuation (X.x b / X.x exi_122) = 1 := by
      refine valuation_of_nonzero_constant_coeff O (div_ne_zero (hx0 b) (hx0 exi_122)) (hA _ h_ne_zero_1195) ?_
      rw [inv_div]
      exact h_loc_84 _ (Algebra.subset_adjoin ⟨exi_122, rfl⟩)
    have key : X.x i / X.x b = X.x i / X.x exi_122 * (X.x b / X.x exi_122)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (X.x exi_122) (X.x b), mul_div_mul_right _ _ (hx0 exi_122)]
    show X.x i / X.x b ∈ S
    rw [key]
    exact S.mul_mem (hSA _ hi) (h_mem_1862 _ (hSA _ h_ne_zero_1195) wed_100)
  refine ⟨eva_108, b', P, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, hsy⟩ := (hmem y).1 hy
    have hs0 : (s : K) ≠ 0 := fun h => hs (by
      have : s = 0 := Subtype.ext h
      rw [this]
      exact q.asIdeal.zero_mem)
    have h_loc_14250 : (s : K)⁻¹ ∈ O := (hmem _).2
      ⟨s, hs, by rw [mul_inv_cancel₀ hs0]; exact (X.exists_chart_for_parameter_fiber b).one_mem⟩
    have intermediate_field_valuation_condition_holds_3 : O.valuation (s : K) = 1 := valuation_of_nonzero_constant_coeff O hs0 (h_loc_84 _ s.2) h_loc_14250
    have : y = (s * y) * (s : K)⁻¹ := by field_simp
    rw [this]
    exact S.mul_mem (h_le_6741 hsy) (h_mem_1862 _ (h_le_6741 s.2) intermediate_field_valuation_condition_holds_3)
  · rintro ⟨s, hs, hsy⟩
    have intermediate_field_valuation_condition_holds_3 := h_mem_1051 s hs
    have hs0 : (s : K) ≠ 0 := fun h => by simp [h] at intermediate_field_valuation_condition_holds_3
    have : y = ((s : K) * y) * (s : K)⁻¹ := by field_simp
    change y ∈ O
    rw [this]
    refine O.mul_mem _ _ (hA _ hsy) (O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, intermediate_field_valuation_condition_holds_3, inv_one]

theorem projective_measure_condition_mono {E : Type} [Field E] [Algebra L E] (Y : ProjectiveImageCriterion L E)
    {μ μ' : ValuationSubring E → ℝ≥0∞} (h : ∀ D, μ' D ≤ μ D) {p : ℕ}
    (hB : projective_measure_condition Y μ' p) :
    projective_measure_condition Y μ p := by
  obtain ⟨m, ω, hind, hω⟩ := hB
  refine ⟨m, ω, hind, fun i D hD => ?_⟩
  obtain ⟨u, a, hu, ha, hreg⟩ := hω i D hD
  refine ⟨u, a, hu, le_trans ?_ ha, hreg⟩
  gcongr
  exact h D

theorem one_le_valuation_weight (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X) (O : ValuationSubring K) :
    1 ≤ valuation_subring_weight Δ O := by
  unfold valuation_subring_weight
  exact le_sup_left

theorem local_contribution_le_of_base_change (X X' : ProjectiveImageCriterion L K) (E : IntermediateField L K)
    (μ μ' : ValuationSubring K → ℝ≥0∞) (hμ : ∀ O, μ' O ≤ μ O)
    (hX : ∀ O, projective_image_valuation_subring_condition X O → projective_image_valuation_subring_condition X' O) (D : ValuationSubring E) :
    restricted_valuation_mass X' μ' E D ≤ restricted_valuation_mass X μ E D := by
  unfold restricted_valuation_mass
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h => ?_
  refine iInf_le_of_le O <| iInf_le_of_le e <| iInf_le_of_le ⟨hX O h.1, h.2⟩ ?_
  gcongr
  exact hμ O

theorem exists_nonzero_weighted_fiber {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) (hrefl : ∀ i, r i i)
    (h_le_3987 : ∀ i j, r i j ∨ r j i) (h_loc_5323 : ∀ i j k, r i j → r j k → r i k) :
    ∃ c, ∀ i, r i c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (Finset.univ.filter fun i => r i c).card) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  by_contra h
  have hci := (h_le_3987 i c).resolve_left h
  have hsub : (Finset.univ.filter fun j => r j c) ⊆ Finset.univ.filter fun j => r j i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact h_loc_5323 _ _ _ hj hci
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨i, by simp [hrefl], by simpa using h⟩)
  exact absurd (hc i (Finset.mem_univ _)) (not_le.2 hlt)

end valued_number_field_subextension

open valued_number_field_subextension in
theorem valued_number_field_subextension : arithmetic_extension_condition_4 := by
  intro hS hC hR L K _ _ _ _ X E hE
  classical
  obtain ⟨h_loc_13118, p, hp, trace_bound_of_entry_bounds, szp_100⟩ := hE
  refine ⟨h_loc_13118, p, hp, trace_bound_of_entry_bounds, fun Y hY => ?_⟩
  obtain ⟨Y', h_arg_7488, hY'⟩ := hR L K X (Finset.univ.image
    fun weighted_polynomial_degree : Fin (Y.M + 1) × Fin (Y.M + 1) => (Y.x weighted_polynomial_degree.1 : K) / (Y.x weighted_polynomial_degree.2 : K))
  obtain ⟨X', h_arg_1350, h_arg_14356⟩ := hS L K Y'
  have hx : ∀ i, (Y.x i : K) ≠ 0 := fun i h => Y.x_ne i (by simpa using h)
  have h_loc_13633 : projective_image_compatibility X' Y := by
    intro b q
    obtain ⟨b', hb'⟩ := h_arg_14356 b
    obtain ⟨c, hc⟩ := exists_nonzero_weighted_fiber (fun i j => (Y.x i : K) / (Y.x j : K) ∈ Y'.exists_chart_for_parameter_fiber b')
      (fun i => by rw [div_self (hx i)]; exact (Y'.exists_chart_for_parameter_fiber b').one_mem)
      (fun i j => by
        have := hY' b' _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
        rwa [inv_div] at this)
      (fun i j k hij hjk => by
        have := (Y'.exists_chart_for_parameter_fiber b').mul_mem hij hjk
        rwa [div_mul_div_comm, mul_comm (Y.x i : K), mul_div_mul_left _ _ (hx j)] at this)
    exact ⟨c, fun i => chart_ring_le_valuation_ring X' b q (hb' (by push_cast; exact hc i))⟩
  have hX : ∀ O, projective_image_valuation_subring_condition X O → projective_image_valuation_subring_condition X' O := fun O hO =>
    projective_valuation_condition_transfer hC X X' (differential_point_configuration_trans h_arg_14356 h_arg_7488) O hO
  exact projective_measure_condition_mono Y (fun D => local_contribution_le_of_base_change X X' E _ _ (fun O => one_le_valuation_weight X _ O) hX D)
    (szp_100 X' Y h_arg_1350 hY h_loc_13633)

end w_arith.ValuedFieldExtensions_1
