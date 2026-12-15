import P.GeneratedSublatticeRedistribute_M98617

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldMatrices_1

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F} (valuation_extension_data_2 : IntegralBasisRealization (ω := ω) B) (e : Basis (GaloisEquivariantPlaneData F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit valuation_extension_data_2 in
theorem log_integral_block_size_le (he : ring_of_integers_pair_basis_condition e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, lie_hom_of_commutator (g k i) ≤ c) :
    Real.log (valued_linear_size (integral_block_matrix e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have eva_108 : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (NumberFieldIntegrality_1.integer_ring_measure_nonneg _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × GaloisEquivariantPlaneData F) × (ι × GaloisEquivariantPlaneData F) => (integral_block_matrix e g p.1 p.2).natAbs)
  rw [valued_linear_size, hp]
  rcases Nat.eq_zero_or_pos (integral_block_matrix e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (abs_integral_block_entry_le e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (lie_hom_of_commutator (g p.1.1 p.2.1)) := by
    rw [lie_hom_of_commutator, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

theorem redistributed_degree_bound (d : SubspaceDegree A) (he : ring_of_integers_pair_basis_condition e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.GeneratedSublattice S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, lie_hom_of_commutator (g k i) ≤ c) :
    d.deg (redistribute_residue_weights valuation_extension_data_2 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + number_field_prime_constant F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (redistribute_residue_weights valuation_extension_data_2 e (S.map (integer_matrix_to_field g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := NumberFieldIntegrality_1.finrank_rat_pos (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (integer_matrix_to_field g) : B.M.Sub ι) = S := int_102.Sub.ext_apply_of_mem fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := redistribute_residue_weights valuation_extension_data_2 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := generated_sublattice_redistribute valuation_extension_data_2 e hS
  have h := d.prime_degree_bounds_map_cast_int_matrix (integral_block_matrix e g) Y hY (integral_block_mul_vec_injective e hg)
  rw [← block_matrix_residue_weights valuation_extension_data_2 e g S] at h
  have h_loc_6126 := FiniteMatrixWeights.local_component_lifting_nonneg_1 (integral_block_matrix e g) hY
  have hlg : Fin_101.eta_100 Y ≤ m * (D + D) := by
    refine (Fin_101.subspace_measure_strict_mono.monotone le_top).trans_eq ?_
    rw [Fin_101.rank_top_eq_card, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (NumberFieldIntegrality_1.integer_ring_measure_nonneg _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have hle_124 : 0 ≤ Real.log (valued_linear_size (integral_block_matrix e g)) := Real.log_natCast_nonneg _
  have exh_100 := log_integral_block_size_le e he g c hc
  have exists_homogeneous_specialization := NumberFieldIntegrality_1.matrix_bound_le_of_row_sparse (integral_block_matrix e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at exists_homogeneous_specialization
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h_le_8600 : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have height_bound_prod : Fin_101.eta_100 Y * Real.log (valued_linear_size (integral_block_matrix e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg exh_100 hle_124 (by positivity)
  have h_le_3673 : 0 ≤ m * (D + D) := by positivity
  have h_le_7226 : integer_matrix_height (integral_block_matrix e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    exists_homogeneous_specialization.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) h_le_3673)
  have hr := NumberFieldIntegrality_1.log_discriminant_nonneg_1 F
  have hr' : 0 ≤ m * (D + D) * log_discriminant F := mul_nonneg h_le_3673 hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold number_field_prime_constant
  nlinarith

end NumberFieldMatrices_1

end w_arith.AllDegreesForm_1
