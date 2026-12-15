import P.SharpPairingEstimates_M04220

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace prime_family_of_matrix_bound
variable {A : MaskedCoefficientBounds}

theorem binary_monomial_entry_bound {s : A.Pol_101} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    lie_hom_of_commutator (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1) () i) ≤ j * Real.log Q := by
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have linear_forms_height_1 : house ((Q : A.Pol_101) : A.F) = Q := by
    rw [show ((Q : A.Pol_101) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1) () i : A.Pol_101) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [weighted_atlas_transform.binary_monomial_row, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.Pol_101) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.Pol_101) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [linear_forms_height_1, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [lie_hom_of_commutator, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_loc_3705) key)

theorem integer_matrix_to_field_mul {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.Pol_101) (b : Matrix κ ι A.Pol_101) :
    integer_matrix_to_field (a * b) = integer_matrix_to_field a * integer_matrix_to_field b :=
  Matrix.map_mul

theorem integer_matrix_to_field_cast_int_matrix {ι κ : Type} (t : Matrix κ ι ℤ) : integer_matrix_to_field (cast_int_matrix A.Pol_101 t) = cast_int_matrix A.F t := by
  ext k i
  simp [cast_int_matrix, integer_matrix_to_field]

theorem binary_monomial_zero_one (e : ℕ) : weighted_atlas_transform.binary_monomial_row ((0 : A.Pol_101), (1 : A.Pol_101)) e = cast_int_matrix A.Pol_101 (weighted_atlas_transform.binary_monomial_row ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [weighted_atlas_transform.binary_monomial_row, cast_int_matrix]

theorem binary_monomial_pairing_bound (homogeneous_component_mem_move : coprime_linear_form_matrix_transform) (h_loc_19495 : SharpPairingEstimates A) {q : Nat.Primes} {n : A.X q}
    (h_loc_9197 : A.B.ValuationPatchCover q n) {s : A.Pol_101} {Q j : ℕ} (hc : IsCoprime s (Q : A.Pol_101)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.local_matrix_mass q (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) S ≠ ∞) :
    A.B.local_subspace_mass q S n ≤ A.B.local_subspace_mass q (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.local_subspace_mass q (S.map (integer_matrix_to_field (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.local_matrix_mass q (weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homogeneous_component_mem_move A.Pol_101 s Q hc
  obtain ⟨hinv, exi_115, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := weighted_atlas_transform.binary_monomial_row ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (integer_matrix_to_field (m (j + 1)))
  have ht' : t = cast_int_matrix A.Pol_101 e₀ * m (j + 1) := by rw [exi_115, binary_monomial_zero_one]
  have h_loc_7392 : integer_matrix_to_field t = cast_int_matrix A.F e₀ * integer_matrix_to_field (m (j + 1)) := by rw [ht', integer_matrix_to_field_mul, integer_matrix_to_field_cast_int_matrix]
  have himage : (S.map (integer_matrix_to_field t) : A.M.Sub Unit) = S₁.map (cast_int_matrix A.F e₀) := by
    rw [h_loc_7392, int_102.Sub.ring_map_comp_compatible]
  have h_loc_22339 : (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) (⊥ : A.M.Sub Unit)).map (integer_matrix_to_field (m (j + 1))) =
      S₁ ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [h_loc_7392, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap]
  have hS := h_loc_19495.1.matrix_sum_identity q (m (j + 1)) (m' (j + 1)) S n hinv h_loc_9197
  have hK := h_loc_19495.1.matrix_sum_identity q (m (j + 1)) (m' (j + 1)) (S ⊓ int_102.Sub.exi_108 (integer_matrix_to_field t) (⊥ : A.M.Sub Unit)) n
    hinv h_loc_9197
  rw [h_loc_22339] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.disjoint_average_norm_dist_bounds q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.pointwise_eq, (A.exi_101 q).local_image_bot]
  have h_loc_13703 : A.B.disjoint_average_norm_dist_bounds q (S₁ ⊓ int_102.Sub.exi_108 (cast_int_matrix A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.disjoint_average_norm_dist_bounds q S₁ ⊓ int_102.Sub.exi_108 e₀ ⊥ := by
    rw [A.B.local_lattice_map_eq_inf, hbot]
  have hle : (A.B.disjoint_average_norm_dist_bounds q S₁).map e₀ ≤ A.B.disjoint_average_norm_dist_bounds q (S₁.map (cast_int_matrix A.F e₀)) := by
    have h := A.B.matrix_bound q (cast_int_matrix A.Pol_101 e₀) S₁
    rwa [A.B.matrix_identity_at_prime, integer_matrix_to_field_cast_int_matrix] at h
  have pri_108 : A.B.op q t (A.B.disjoint_average_norm_dist_bounds q S) ≤ (A.B.disjoint_average_norm_dist_bounds q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrix_identity_at_prime]
    exact int_102.Sub.map_monomial_1 _ (A.B.matrix_bound q _ S)
  have hrel : (A.exi_101 q).T.rel (A.B.disjoint_average_norm_dist_bounds q (S₁.map (cast_int_matrix A.F e₀))) ((A.B.disjoint_average_norm_dist_bounds q S₁).map e₀) ≤
      A.B.local_matrix_mass q t S := by
    rw [PrimeLocalModels.local_matrix_mass, himage]
    exact MatrixSubspaces_1.rel_antitone_right_1 _ _ pri_108
  have h_loc_3471 := Closed_1.relative_subobject_weight_le e₀ (A.B.prime_congruence_1 q S₁).1 (h_loc_13703 ▸ (A.B.prime_congruence_1 q _).1)
    (A.B.prime_congruence_1 q (S₁.map (cast_int_matrix A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [PrimeLocalModels.local_subspace_mass]
  rw [h_loc_13703]
  linarith [ENNReal.toReal_mono hfin hrel]

end prime_family_of_matrix_bound

open prime_family_of_matrix_bound in
theorem prime_family_of_matrix_estimate : prime_family_of_matrix_bound := by
  intro homogeneous_component_mem_move A q n s Q j S 𝔓 h_loc_19495 h_loc_9197 hQ hc hs h_loc_15247 hq t
  obtain ⟨eva_108, hvol⟩ := h_loc_19495.2 t S (j * Real.log Q) (insert q 𝔓) h_loc_15247
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => binary_monomial_entry_bound hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := binary_monomial_pairing_bound homogeneous_component_mem_move h_loc_19495 h_loc_9197 hc S (eva_108 q)
  have hlg : Fin_101.eta_100 (S.map (integer_matrix_to_field t) : A.M.Sub Unit) ≤ 1 := by
    have h := Fin_101.subspace_measure_strict_mono.monotone (le_top : (S.map (integer_matrix_to_field t) : A.M.Sub Unit) ≤ ⊤)
    rwa [Fin_101.rank_top_eq_card, Fintype.card_unit, Nat.cast_one, one_mul, A.paired_integrals_eq_diagonal] at h
  have h_le_3117 : 0 ≤ number_field_height_constant A.F := by unfold number_field_height_constant; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left h_le_3117 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [masked_submodule_weight, indexed_number_field_real_constant]
  push_cast at hvol ⊢
  nlinarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
