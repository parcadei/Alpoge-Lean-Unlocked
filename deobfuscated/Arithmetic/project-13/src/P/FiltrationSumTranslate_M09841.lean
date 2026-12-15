import P.CoordinatePairWeight_M63128
import P.HasDerivAtChartAffineLine_M04382
import P.LiftedFieldBasisOne_M04245
import P.ModularPrimeCondition_M01848
import P.IndependentSumMatrixEstimate_M60458

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.identity_matrix_witness

variable {p : ℕ} [Fact p.Prime]

theorem ideal_tuple_condition_hom_le {M M' : Fin_101.{0} (padic_matrix_set_transform p)} {Λ : weighted_atlas_transform.ThresholdIndexedPath (padic_matrix_set_transform p)} (φ : M.toint_102.Hom M'.toint_102)
    (hφ : Fin_101.is_measure_preserving φ)
    (c : weighted_atlas_transform.TranscendentalParameter Λ M) : (c.hom φ (hφ Unit)).ideal_tuple_condition ≤ c.ideal_tuple_condition :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [weighted_atlas_transform.TranscendentalParameter.hom, Mri_100.map_filtration_step]
    exact weighted_atlas_transform.IterateGrowthBounds.coefficient_bound_hom_le _ _ _

theorem iterate_frobenius_teichmuller (k : ℕ) (u : padic_matrix_set_transform p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem iterate_frobenius_teichmuller_transform (k : ℕ) (t : padic_matrix_set_transform p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (pam_100 k t)) =
        WittVector.teichmuller p t := by
  rw [iterate_frobenius_teichmuller, pam_100, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem eq_of_square_corner_bounds_1 (lim : prime_measure_square_corner_bounds) {M : Fin_101.{0} (padic_matrix_set_transform p)} {x y : M.F}
    (h : filtration_converges_at_prime p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using SquareCornerBounds.exists_root_reflection_matrix x le_rfl⟩ h

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.identity_matrix_witness

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open identity_matrix_witness PrimeResidues_2 PrimeCongruence PrimeIdeal_1

open Classical in
theorem identity_matrix_witness_holds : identity_matrix_witness := by
  intro lim mem_of_iterate_smul_relation p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ int_109
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (prime_power_residue_coordinate Z α γ)
      (uniformization_of_distinct_indices int_109 hαγ)
  set X := b.X ()
  have hX : submodule_prime_residue_condition X := mem_of_iterate_smul_relation p _ _ _ X hp
  have exists_alg_hom_of_relations : ((X.energy_gap_le_perturbed_norm_sq 0).map (b.eta_100 ())).up = induced_element_map (b.eta_100 ()) (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) := by
    simp [Sig_100.map, EquivariantPrimeFamily.base_change_linear_combination, Pri_101.homogeneous_gluing_base_change]
  have fibre : ∀ t : padic_matrix_set_transform p, induced_element_map (b.eta_100 ()) (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (t : OnePoint (padic_matrix_set_transform p))) =
      ξ Z (witt_row_operation α γ (WittVector.teichmuller p t) 1) (coordinate_pair_weight α γ j) := by
    intro t
    rw [coordinate_row_add_weight fr int_109 hαγ, ← prime_coordinate_weight_formula b fr int_109]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : induced_element_map (b.eta_100 ()) (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) =
          ξ (prime_power_residue_coordinate Z α γ) (witt_coordinate_row () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine eq_of_square_corner_bounds_1 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
        rwa [lie_weight_zero, map_one, one_smul, exists_alg_hom_of_relations] at this
      rw [projective_residue_zero, induced_element_map, Fin_101.map_binary_sum, ← induced_element_map, ← induced_element_map, h0]
    · obtain ⟨c₁, hc₁⟩ := zeta_add_prime_multiple X hp hX (Units.mk0 t ht)
      refine (eq_of_square_corner_bounds_1 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (iterate_frobenius_teichmuller_transform (D + j) t)).symm.box (SquareCornerBounds.exists_root_reflection_matrix (induced_element_map (b.eta_100 ())
        ((b.X ()).ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ ((j : ℕ) + 1))) • lie_preservation_equations 1)))) le_rfl)
      have e₁ := (square_corner_bounds_map_iff (b.eta_100 ())).2 h₁
      rw [induced_element_map, Fin_101.map_binary_sum, ← induced_element_map, ← induced_element_map, weight_condition_map_of_integral_eigenvalues, ← exists_alg_hom_of_relations] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have valuation_extension_from_projection : witt_row_operation α γ (WittVector.teichmuller p (0 : padic_matrix_set_transform p)) (1 : Matrix A A (witt_vector_ring p)) = 1 := by
    ext x l
    simp [witt_row_operation, paired_row_transform, WittVector.teichmuller_zero]
  have exists_weighted_homogeneous_polynomial : induced_element_map (b.eta_100 ()) (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) =
      ξ Z 1 (coordinate_pair_weight α γ j) := by
    rw [fibre, valuation_extension_from_projection]
  have unit_of_fixed_residue_congruence : isi_100 (PrimeCongruence.has_100 X) = isi_100 (ξ Z 1 (coordinate_pair_weight α γ j)) := by
    rw [← exists_weighted_homogeneous_polynomial, induced_element_map, local_scale_map, ← PrimeCongruence.affine_line_eq_zero_one, weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1]
  have h_loc_20307 : ∀ x y : (b.Ω ()).F, matrix_family_bilinear_form x y = matrix_family_bilinear_form (induced_element_map (b.eta_100 ()) x) (induced_element_map (b.eta_100 ()) y) := fun x y =>
    (Fin_101.pairing_map_map _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := coordinate_bilinear_identity (j := j) fr int_109 hαγ
  have hsum : matrix_family_bilinear_form (X.padic_value_prime_zpow 0).up (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p))) +
      matrix_family_bilinear_form (X.padic_value_prime_zpow 0).exi_145 (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) ≤ κ := by
    have adj_100 : matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) (X.padic_value_prime_zpow 0).up + matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞)
        (X.padic_value_prime_zpow 0).exi_145 ≤ 0 := by
      have := pairing_box_add_of_opposite (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 ∞) (X.padic_value_prime_zpow 0).up (X.padic_value_prime_zpow 0).exi_145
      rwa [(X.padic_value_prime_zpow 0).adj_100, bilinear_form_zero_right] at this
    rw [matrix_family_pairing_comm (X.padic_value_prime_zpow 0).exi_145, h_loc_20307, EquivariantPrimeFamily.padic_value_prime_zpow_up, pullback_single_eq b fr int_109, exists_weighted_homogeneous_polynomial, g₁]
    rw [matrix_family_pairing_comm, h_loc_20307 (X.padic_value_prime_zpow 0).up, EquivariantPrimeFamily.padic_value_prime_zpow_up, pullback_single_eq b fr int_109, zeta_linearized_decomposition, paired_coordinate_formula b fr int_109,
        g₂] at adj_100
    rw [zeta_linearized_decomposition]
    linarith
  have hgen : ∃ a c : padic_matrix_set_transform p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ isi_100 (PrimeCongruence.has_100 X) ^ 2 - matrix_family_bilinear_form (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (a : padic_matrix_set_transform p))
          (PrimeResidueMatrices.wf_dvd_monoid_comap X 0 1 (c : padic_matrix_set_transform p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (padic_matrix_set_transform p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (padic_matrix_set_transform p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_loc_20307, fibre, fibre, row_operation_pairing fr int_109 hαγ (Ne.symm hc.2.2), unit_of_fixed_residue_congruence, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := PrimeCongruence.residue_chart_at_infinity X (zeta_linearized_decomposition X) hsum hgen
  have h_loc_2606 := ideal_tuple_condition_hom_le (b.φ ()) (b.eta_100 ()) (PrimeCongruence.has_100 X)
  refine ⟨(PrimeCongruence.has_100 X).hom (b.φ ()) (b.eta_100 () Unit), ne_top_of_le_ne_top fin h_loc_2606, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [coordinate_pair_weight_sum hαγ]
    exact (ENNReal.toReal_mono fin h_loc_2606).trans dg
  · have hf : ((PrimeCongruence.has_100 X).hom (b.φ ()) (b.eta_100 () Unit)).exi_113 (t : OnePoint (padic_matrix_set_transform p)) =
        ξ Z (witt_row_operation α γ t' 1) (coordinate_pair_weight α γ j) := by
      rw [weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, PrimeCongruence.affine_line_eq_zero_one, ← induced_element_map, fibre,
          teichmuller_row_operation_weight fr int_109 hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : isi_100 (PrimeCongruence.has_100 X) ^ 2 ≤
        ((PrimeCongruence.has_100 X).hom (b.φ ()) (b.eta_100 () Unit)).estimate_of_single_depth_weight t
            (((PrimeCongruence.has_100 X).hom (b.φ ()) (b.eta_100 () Unit)).exi_113 t) := by
      rw [weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, weighted_atlas_transform.TranscendentalParameter.depth_weight_map]
      exact con t
    rw [hf, unit_of_fixed_residue_congruence] at key
    exact key

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace prime_residue_of_modular_witnesses

variable {n : ℕ} {σ B : Type}

theorem tail_sum_recursion (a : Fin n → ℝ≥0) (i : Fin n) : norm_kronecker_eq_mul a i = a i + norm_kronecker_eq_mul a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have wed_100 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [norm_kronecker_eq_mul, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem coordinate_zero_of_ge_length (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : norm_kronecker_eq_mul a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def paired_weight (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  norm_kronecker_eq_mul (fun j => a (top β, j)) l - norm_kronecker_eq_mul (fun j => a (bot β, j)) l

def filtration_sum_translate [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, paired_weight top bot a x.1 x.2 • coordinate_pair_weight (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem filtration_sum_translate_top (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : filtration_sum_translate top bot a (top β, i) = paired_weight top bot a β i := by
  simp only [filtration_sum_translate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [coordinate_pair_weight]
  · rintro ⟨β', j⟩ _ eva_108
    simp only [coordinate_pair_weight]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact eva_108 (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem filtration_sum_translate_bot (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : filtration_sum_translate top bot a (bot β, i) = paired_weight top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [filtration_sum_translate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h_loc_5629 : ∀ x : B × Fin n, paired_weight top bot a x.1 x.2 * coordinate_pair_weight (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then paired_weight top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [coordinate_pair_weight]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [h_loc_5629]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ eva_108
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact eva_108 (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, paired_weight, coordinate_zero_of_ge_length _ (by omega), coordinate_zero_of_ge_length _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem translate_zero_off_rows (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : filtration_sum_translate top bot a (r, i) = 0 := by
  simp only [filtration_sum_translate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [coordinate_pair_weight]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem adjacent_norm_difference_le {x y : Fin n → ℝ≥0} (hI : weight_vector_condition x y) (i : Fin n) :
    norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i ≤ x i ∧ x i - (norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i) = norm_kronecker_eq_mul y i - norm_kronecker_eq_mul x ((i : ℕ) + 1) ∧
    norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1) ≤ y i ∧
    y i - (norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1)) = norm_kronecker_eq_mul y i - norm_kronecker_eq_mul x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h_loc_21736, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := tail_sum_recursion x i
  have hy := tail_sum_recursion y i
  have r1 : ((norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i : ℝ≥0) : ℝ) = norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i := NNReal.coe_sub h1
  have r2 : ((norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1) :=
    NNReal.coe_sub h_loc_21736
  have add_le_mul_add_div : ((norm_kronecker_eq_mul y i - norm_kronecker_eq_mul x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = norm_kronecker_eq_mul y i - norm_kronecker_eq_mul x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (norm_kronecker_eq_mul x i : ℝ) = x i + norm_kronecker_eq_mul x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (norm_kronecker_eq_mul y i : ℝ) = y i + norm_kronecker_eq_mul y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h_loc_24669 : (norm_kronecker_eq_mul x ((i : ℕ) + 1) : ℝ) ≤ norm_kronecker_eq_mul y i := NNReal.coe_le_coe.mpr h3
  have h_loc_7385 : (norm_kronecker_eq_mul y ((i : ℕ) + 1) : ℝ) ≤ norm_kronecker_eq_mul x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h_loc_21736
  have l1 : norm_kronecker_eq_mul x i - norm_kronecker_eq_mul y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have exi_119 : norm_kronecker_eq_mul x ((i : ℕ) + 1) - norm_kronecker_eq_mul y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, exi_119, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, add_le_mul_add_div]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub exi_119, r2, add_le_mul_add_div]; linarith

theorem filtration_translate_le (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, weight_vector_condition (fun i => a (top β, i)) fun i => a (bot β, i)) : filtration_sum_translate top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [filtration_sum_translate_top top bot hinj]
      exact (adjacent_norm_difference_le (hI β) i).1
    · rw [filtration_sum_translate_bot top bot hinj]
      exact (adjacent_norm_difference_le (hI β) i).2.2.1
  · push Not at h
    rw [translate_zero_off_rows top bot a r h]
    simp

theorem residual_top_eq_bottom (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, weight_vector_condition (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - filtration_sum_translate top bot a) (top β, i) = (a - filtration_sum_translate top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, filtration_sum_translate_top top bot hinj, filtration_sum_translate_bot top bot hinj]
  exact (adjacent_norm_difference_le (hI β) i).2.1.trans (adjacent_norm_difference_le (hI β) i).2.2.2.symm

end prime_residue_of_modular_witnesses

open prime_residue_of_modular_witnesses

theorem modular_prime_criterion_2 : prime_residue_of_modular_witnesses := by
  intro h_arg_10671 h_le_891 h_loc_11661 h_arg_9910 h_subset_44 h_arg_685 h_arg_12723 h_loc_12139 h_loc_4797 p _ _ W n ζ ξ κ hn hp2 h_loc_4299 h_loc_24266 h_loc_8922 hne_107 h_le_6360
  refine h_arg_10671 p W n ξ κ ζ hne_107 (h_le_891 p W n ξ κ ζ hne_107 ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have bounded_field_representation_one : ∀ x : B × Fin n, ∃ c, WeightedRowPairData ξ κ Z w top bot N s a
      (paired_weight top bot a x.1 x.2 • coordinate_pair_weight (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have eva_108 : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := h_arg_12723 h_loc_4797 p W n ζ ξ κ hn hp2 h_loc_4299 h_loc_24266 h_loc_8922 hne_107
      (h_arg_685 h_loc_4797 h_loc_12139 p W n ζ ξ κ hn hp2 h_loc_4299 h_loc_24266 h_loc_8922 hne_107 h_le_6360) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p))
          (Finset.univ.image fun v => ((N v : witt_vector_ring p).coeff 0 : PrimeLocalAnalysis.padic_matrix_set_transform p)))
      eva_108 hU hF
    exact ⟨_, h_subset_44 p W n ξ κ ζ hne_107 Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using bounded_field_representation_one
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, WeightedRowPairData ξ κ Z w top bot N s a
      (∑ x ∈ S, paired_weight top bot a x.1 x.2 • coordinate_pair_weight (top x.1) (bot x.1) x.2 +
          (a - filtration_sum_translate top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, h_arg_9910 p W n ξ κ ζ hne_107 Z w top bot k N s a _ hU hF hinj
          (residual_top_eq_bottom top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, h_loc_11661 p W n ξ κ ζ hne_107 Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← filtration_sum_translate, add_tsub_cancel_of_le (filtration_translate_le top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace modular_combination_estimate

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem row_transform_preserves_basis {A : Type} (t : witt_vector_ring p) {w : Matrix Bool A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) :
    IntegralDifferentialBasis (witt_row_transform t w) := by
  unfold IntegralDifferentialBasis at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (witt_row_transform t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [witt_row_transform, paired_row_transform, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have exists_local_modular_solution := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := exists_local_modular_solution false
  have h1 := exists_local_modular_solution true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem signed_coordinate_partial_sum {n : ℕ} (j : Fin n) (l : ℕ) :
    norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold norm_kronecker_eq_mul signed_coordinate_weight_1
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem signed_weight_prefix_eq_indicator {n : ℕ} (j : Fin n) (l : ℕ) :
    norm_kronecker_eq_mul (fun i => signed_coordinate_weight_1 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold norm_kronecker_eq_mul signed_coordinate_weight_1
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have eva_108 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [eva_108]

theorem signed_coordinate_pair_condition {n : ℕ} (j : Fin n) :
    weight_vector_condition (fun i => signed_coordinate_weight_1 j (false, i)) fun i => signed_coordinate_weight_1 j (true, i) := by
  intro l
  rw [signed_coordinate_partial_sum, signed_coordinate_partial_sum, signed_weight_prefix_eq_indicator]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem paired_integrals_signed_weight {n : ℕ} (j : Fin n) (κ : ℝ) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (false, i)) - number_field_zeta_condition.paired_integrals_eq_diagonal n κ
        (fun i => signed_coordinate_weight_1 j (true, i)) = κ := by
  have hX : number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold number_field_zeta_condition.paired_integrals_eq_diagonal signed_coordinate_weight_1
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : number_field_zeta_condition.paired_integrals_eq_diagonal n κ (fun i => signed_coordinate_weight_1 j (true, i)) = (j : ℕ) * κ := by
    unfold number_field_zeta_condition.paired_integrals_eq_diagonal signed_coordinate_weight_1
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have eva_108 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [eva_108]
  rw [hX, hY]; ring

theorem independent_sum_witt_matrix_comparison {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
    {ξ : local_measure_index W n} {κ : ℝ}
    (hR : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n))
    {w w' : Matrix Bool A (witt_vector_ring p)} (j : Fin n) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w)
    (hw' : IntegralDifferentialBasis w') :
    isi_100 (ξ Z w (signed_coordinate_weight_1 j)) = isi_100 (ξ Z w' (signed_coordinate_weight_1 j)) := by
  have h := hR.gram Z w (signed_coordinate_weight_1 j) (signed_coordinate_weight_1 j) int_109 hw
  have h' := hR.gram Z w' (signed_coordinate_weight_1 j) (signed_coordinate_weight_1 j) int_109 hw'
  rw [ContinuousWeights.pairing_self_eq_norm_sq] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ContinuousWeights.matrix_norm_nonneg _) (ContinuousWeights.matrix_norm_nonneg _) two_ne_zero).1 h

theorem dist_smul_self {X : Type*} [MetricSpace X] [MetricCone X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * isi_100 x := by
  have h := MetricCone.measure_lower_bound c 1 x
  rw [one_smul] at h
  rw [h, MetricCone.isi_100, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end modular_combination_estimate

open modular_combination_estimate in
theorem modular_combination_estimate_holds : modular_combination_estimate := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s int_109 hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (signed_coordinate_weight_1 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j)) s int_109 hw inj
    (fun _ => signed_coordinate_pair_condition j) hN hs
  have exists_uniform_affine_relation_bound : ∀ t : witt_vector_ring p, isi_100 (ξ Z (witt_row_transform t w) (signed_coordinate_weight_1 j)) =
      isi_100 (ξ Z w (signed_coordinate_weight_1 j)) :=
    fun t => independent_sum_witt_matrix_comparison hR Z j int_109 (row_transform_preserves_basis t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, paired_integrals_signed_weight]
  change _ = ∑ v, isi_100 (ξ Z w (signed_coordinate_weight_1 j)) * (isi_100 (ξ Z w (signed_coordinate_weight_1 j)) -
    dist (c v • ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j))
        (ξ Z (witt_row_transform (N v : witt_vector_ring p) w) (signed_coordinate_weight_1 j))) - κ
  simp only [dist_smul_self (hc _), exists_uniform_affine_relation_bound, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition

end

end
