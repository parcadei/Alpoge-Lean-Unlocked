import P.ResidueWeightSumEq_M36907
import P.ImageTopEqPower_M50779
import P.GeneratedSupAndBound_M08141

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace NumberFieldMatrices_1

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F} {e : Basis (GaloisEquivariantPlaneData F) ℤ (𝓞 F × 𝓞 F)}

private theorem integral_bound_mul_two_le (m n : ℕ) (hn : 0 < n) :
    scaled_observable_preserves_invariant_tensors (m * (2 * n)) ≤ 2 * n * (scaled_observable_preserves_invariant_tensors m + m * (1 + Real.log n)) := by
  unfold scaled_observable_preserves_invariant_tensors
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have exh_100 : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [exh_100]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]

private theorem integral_block_entry_abs_le (he : ring_of_integers_pair_basis_condition e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, lie_hom_of_commutator (t k i) ≤ c) (k : κ × GaloisEquivariantPlaneData F) (i : ι × GaloisEquivariantPlaneData F) :
    (integral_block_matrix e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (lie_hom_of_commutator (t k.1 i.1)) := by
    rw [lie_hom_of_commutator, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (abs_integral_block_entry_le e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((integral_block_matrix e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'

private theorem log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]

theorem subspace_degree_local_bound (d : SubspaceDegree A) (exists_uniform_valuation_bound_of_is_algebraic : IntegralBasisLocalModel (ω := ω) B) (he : ring_of_integers_pair_basis_condition e) :
    local_model_degree_condition (local_model_degree_of_bound exists_uniform_valuation_bound_of_is_algebraic.toIntegralBasisRealization e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set valuation_extension_data_2 := exists_uniform_valuation_bound_of_is_algebraic.toIntegralBasisRealization
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := redistribute_residue_weights valuation_extension_data_2 e S
  have hY : A.GeneratedSublattice Y := generated_sublattice_redistribute valuation_extension_data_2 e hS
  have hsum := d.summable (integral_block_matrix e t) Y hY
  have hidx : ∀ ℓ, A.local_matrix_error ℓ (integral_block_matrix e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.local_matrix_mass ℓ t S) := fun ℓ => by
    rw [local_error_extension, integral_basis_span_bound exists_uniform_valuation_bound_of_is_algebraic]
  have hfin : ∀ ℓ, B.local_matrix_mass ℓ t S ≠ ∞ := fun ℓ htop => DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have h_loc_17422 : ∀ ℓ, A.prime_subspace_weight ℓ (integral_block_matrix e t) Y = 2 * finrank ℚ F * (B.local_matrix_mass ℓ t S).toReal := fun ℓ => by
    rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (integral_block_matrix e t) Y ≤ A.local_component_lifting (integral_block_matrix e t) Y :=
    (DenseRationalPlaceSystem.summable_log_prime_matrix_measure hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (integral_block_matrix e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.local_matrix_mass ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [h_loc_17422]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := has_hilbert_growth.valuation_bound_linear_combination d hY hq (integral_block_entry_abs_le he t ht)
  rw [SubspaceDegree.compact_chart_density_gluing, ← residue_weights_matrix_image valuation_extension_data_2 e t S, ← block_matrix_residue_weights valuation_extension_data_2 e t S, ratio_multiplier_extension] at hvol
  have exh_100 := log_ceil_exp_le hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have h_loc_3603 : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + number_field_height_constant F := by
    unfold number_field_height_constant
    linarith
  have hlg := Fin_101.subspace_measure_nonneg_1 (S.map (integer_matrix_to_field t) : B.M.Sub κ)
  have height_bound_prod := mul_le_mul_of_nonneg_left h_loc_3603 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × GaloisEquivariantPlaneData F) + Fintype.card (κ × GaloisEquivariantPlaneData F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have exists_homogeneous_specialization := integral_bound_mul_two_le (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at exists_homogeneous_specialization
  push_cast at exists_homogeneous_specialization
  simp only [transported_degree_eq_div]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.local_matrix_mass ℓ t S).toReal
  set R := Fin_101.eta_100 (S.map (integer_matrix_to_field t) : B.M.Sub κ) * (c + number_field_height_constant F) +
      2 * (scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (redistribute_residue_weights valuation_extension_data_2 e (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) ⊥)) / (2 * D) -
      d.deg (redistribute_residue_weights valuation_extension_data_2 e (S.map (integer_matrix_to_field t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (redistribute_residue_weights valuation_extension_data_2 e (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) ⊥)) / (2 * D) -
        d.deg (redistribute_residue_weights valuation_extension_data_2 e (S.map (integer_matrix_to_field t))) / (2 * D) + σ) = d.deg Y -
        d.deg (redistribute_residue_weights valuation_extension_data_2 e (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) ⊥)) -
        d.deg (redistribute_residue_weights valuation_extension_data_2 e (S.map (integer_matrix_to_field t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have projection_relations_vanish : 2 * D * R = 2 * D * Fin_101.eta_100 (S.map (integer_matrix_to_field t) : B.M.Sub κ) * (c + number_field_height_constant F) +
        2 * (2 * D * (scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [projection_relations_vanish]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end NumberFieldMatrices_1

end w_arith.AllDegreesForm_1
