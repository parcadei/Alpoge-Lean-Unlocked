module

public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.ConeOfNonnegativeFamily_M90789
public import P.MatrixFactorZero_M50049
public import P.ConstantRadiusFamilyEstimate_M39815
public import P.SimultaneousValuationWitnessEq_M41928
public import P.BilinearFormOfIndep_M28048
public import P.SumSmulOneRows_M86147
public import P.PairedIntegralsZero_M38456

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIndexBounds
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem independent_witt_coordinate_estimate (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) {k : ℕ} {Y : characteristic_locus → Fin k}
    (hY : Indep (fun ω α => Z α ω) Y) {i : Fin (r + 1)} (height_bihomogeneous_le : ∀ l, l ≠ i → c l = 0) :
    matrix_family_bilinear_form (witt_lift_matrix_condition W (exi_114 (fun ω α => Z α ω) Y)) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) ≤ sign_weight p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) := by
  classical
  obtain ⟨cp, hcp⟩ : ∃ cp : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cp l = c i := ⟨fun _ => c i, fun _ => rfl⟩
  obtain ⟨cm, commute_adjoin_of_commute_pow⟩ : ∃ cm : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cm l = if l = i then 0 else c i :=
    ⟨fun l => if l = i then 0 else c i, fun _ => rfl⟩
  have h_loc_2843 : coefficient_level_condition (m + 1) cp :=
    ⟨fun l => by rw [hcp l]; exact hc.1 i, fun l j hj => by rw [hcp l]; exact hc.2 i j hj⟩
  have h_loc_22633 : coefficient_level_condition (m + 1) cm := by
    refine ⟨fun l => ?_, fun l j hj => ?_⟩
    · rw [commute_adjoin_of_commute_pow l]
      split_ifs
      exacts [antitone_const, hc.1 i]
    · rw [commute_adjoin_of_commute_pow l]
      split_ifs
      exacts [rfl, hc.2 i j hj]
  have h_loc_1503 : exi_102 (m + 1) cp = exi_102 (m + 1) c + exi_102 (m + 1) cm := by
    funext q
    obtain ⟨l, j⟩ := q
    simp only [exi_102, Pi.add_apply, hcp, commute_adjoin_of_commute_pow]
    by_cases h : l = i
    · rw [h]; simp
    · simp [h, height_bihomogeneous_le l h]
  have h_loc_8952 : IntegralDifferentialBasis (scalar_step_matrix r x) :=
    ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det (by rw [det_elementary_matrix_1]; exact isUnit_one)
  have bounded_field_representation_one : IntegralDifferentialBasis (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) :=
    ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det (by rw [det_one]; exact isUnit_one)
  have wed_100 : scalar_step_matrix r x i i = 1 := by simp [scalar_step_matrix]
  obtain ⟨h_loc_20222, hw'⟩ := PrimeMeasureSeries.constant_row_identity_weight S hξ int_109 i (scalar_step_matrix r x i) wed_100 (exi_102 (m + 1) cp)
    (fun l j => by simp only [exi_102, hcp])
  have hrows : ∀ w₁ w₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p), IntegralDifferentialBasis w₁ → IntegralDifferentialBasis w₂ →
      ∀ s : Finset (Fin (r + 1)), (∀ l ∈ s, w₁ l = w₂ l) → ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0,
        (∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ s → a q = 0) → ξ Z w₁ a = ξ Z w₂ a := by
    intro w₁ w₂ h₁ h₂ s hs a ha
    have hoff : ∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ Set.range (Function.Embedding.subtype (· ∈ s)) → a q = 0 :=
      fun q hq => ha q fun hs' => hq ⟨⟨q.1, hs'⟩, rfl⟩
    have e : w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id = w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id := by
      funext l k
      exact congrFun (hs l.1 l.2) k
    have e₁ : ξ Z w₁ a = ξ Z (w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₁ (Function.Embedding.subtype (· ∈ s)) a int_109 h₁ hoff
    have e₂ : ξ Z w₂ a = ξ Z (w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₂ (Function.Embedding.subtype (· ∈ s)) a int_109 h₂ hoff
    rw [e₁, e₂, e]
  have number_field_polynomial_4 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i (scalar_step_matrix r x i)) (exi_102 (m + 1) c) =
      ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c) :=
    hrows _ _ hw' h_loc_8952 {i} (fun l hl => by rw [Finset.mem_singleton.1 hl, updateRow_self]) _ fun q hq => by
      have h := height_bihomogeneous_le q.1 fun h' => hq (Finset.mem_singleton.2 h')
      simp [exi_102, h]
  have double_block_equiv_1 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i (scalar_step_matrix r x i)) (exi_102 (m + 1) cm) =
      ξ Z 1 (exi_102 (m + 1) cm) :=
    hrows _ _ hw' bounded_field_representation_one (Finset.univ.erase i) (fun l hl => updateRow_ne (Finset.ne_of_mem_erase hl)) _ fun q hq => by
      have h : q.1 = i := by
        by_contra h'
        exact hq (Finset.mem_erase.2 ⟨h', Finset.mem_univ _⟩)
      simp [exi_102, commute_adjoin_of_commute_pow, h]
  have log_height_add_le_of_finrank_le : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i (scalar_step_matrix r x i))
      (exi_102 (m + 1) c + exi_102 (m + 1) cm) =
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i (scalar_step_matrix r x i)) (exi_102 (m + 1) c) ⊞₂
        ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).updateRow i (scalar_step_matrix r x i)) (exi_102 (m + 1) cm) :=
    hξ.2.add Z _ (exi_102 (m + 1) c) (exi_102 (m + 1) cm) int_109 hw'
  have hbase : ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0, ξ Z 1 a = S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) Z a :=
    fun a => hξ.2.base Z a int_109
  have h_loc_6181 : ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c) ⊞₂ ξ Z 1 (exi_102 (m + 1) cm) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S (m + 1) (eq_zero_of_forall_lie_eq_zero cp U) (fun ω α => Z α ω) := by
    rw [← number_field_polynomial_4, ← double_block_equiv_1, ← log_height_add_le_of_finrank_le, ← h_loc_1503, h_loc_20222, hbase, simultaneous_valuation_witness_eq S h_loc_2843 hU hUI int_109]
  have h_loc_7539 : ξ Z 1 (exi_102 (m + 1) cm) = com_125.Cone.homogeneous_mem_span_of_degree_gt S (m + 1) (eq_zero_of_forall_lie_eq_zero cm U) (fun ω α => Z α ω) := by
    rw [hbase, simultaneous_valuation_witness_eq S h_loc_22633 hU hUI int_109]
  have hmp := LocalPrimeMeasure_3.bilinear_form_of_indep S
    (fun l => PrimeDistribution_9.prime_measure_family_nonnegative h_loc_2843 hU hUI l) int_109 hY
  have hmm := LocalPrimeMeasure_3.bilinear_form_of_indep S
    (fun l => PrimeDistribution_9.prime_measure_family_nonnegative h_loc_22633 hU hUI l) int_109 hY
  have height_bound_scaled_monomial := pairing_box_add_of_opposite (witt_lift_matrix_condition W (exi_114 (fun ω α => Z α ω) Y)) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) (ξ Z 1 (exi_102 (m + 1) cm))
  rw [h_loc_6181, hmp, h_loc_7539, hmm] at height_bound_scaled_monomial
  have h_loc_18941 : ∑ l, com_125.Cone.paired_integrals_eq_diagonal p (m + 1) (eq_zero_of_forall_lie_eq_zero cp U l) =
      sign_weight p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) + ∑ l, com_125.Cone.paired_integrals_eq_diagonal p (m + 1) (eq_zero_of_forall_lie_eq_zero cm U l) := by
    unfold sign_weight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · rw [h]
      have h0 : eq_zero_of_forall_lie_eq_zero cm U i = fun _ _ => 0 := by
        funext j μ
        simp [eq_zero_of_forall_lie_eq_zero, commute_adjoin_of_commute_pow]
      have h1 : eq_zero_of_forall_lie_eq_zero cp U i = eq_zero_of_forall_lie_eq_zero c U i := by
        funext j μ
        simp [eq_zero_of_forall_lie_eq_zero, hcp]
      rw [h0, h1, PrimeDistribution_9.paired_integrals_zero, add_zero]
    · have h0 : eq_zero_of_forall_lie_eq_zero c U l = fun _ _ => 0 := by
        funext j μ
        simp [eq_zero_of_forall_lie_eq_zero, height_bihomogeneous_le l h]
      have h1 : eq_zero_of_forall_lie_eq_zero cp U l = eq_zero_of_forall_lie_eq_zero cm U l := by
        funext j μ
        simp [eq_zero_of_forall_lie_eq_zero, hcp, commute_adjoin_of_commute_pow, h]
      rw [h0, h1, PrimeDistribution_9.paired_integrals_zero, zero_add]
  linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIndexBounds
