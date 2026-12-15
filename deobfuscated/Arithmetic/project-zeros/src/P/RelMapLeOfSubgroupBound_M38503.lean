module
public import P.CastIntMatrixMul_M16543
public import P.RelInfScaleLe_M04907
public import P.ProdDifferencesEqSignedFactorials_M97120
import P.RelTriangle_M51352
import P.RelNeTopOfGenericFiberwise_M93406
import P.PowUnit_M60539

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem monomial_row_progression_bound {T : Closed_1} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (j : Fin J) :
    (U.pow (Fin J)).exi_108 (integer_shift_matrix v P J N) ≤ U.exi_108 (binary_monomial_row ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N) := by
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.aeval_mem_submodule_pow] at hx
  rw [int_102.Sub.mem_matrix_preimage_iff]
  convert hx j using 1
  funext _
  simp [binary_map_apply_eq_sum, binary_monomial_row, integer_shift_matrix]

theorem progression_matrix_bound {T : Closed_1} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (A : T.Sub (Fin N))
    (h : ∀ j : Fin J, A ≤ U.exi_108 (binary_monomial_row ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N)) :
    A ≤ (U.pow (Fin J)).exi_108 (integer_shift_matrix v P J N) := by
  rw [int_102.Sub.le_iff_pointwise]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.aeval_mem_submodule_pow]
  intro j
  have hj := (int_102.Sub.le_iff_pointwise.mp (h j)) hx
  rw [int_102.Sub.mem_matrix_preimage_iff] at hj
  convert hj using 1
  funext _
  simp [binary_map_apply_eq_sum, binary_monomial_row, integer_shift_matrix]

theorem rel_inf_le_sum {T : Closed_1} {ι K : Type} [Fintype ι] (A : T.Sub ι) (B : K → T.Sub ι) (s : Finset K) :
    T.rel A (s.inf B) ≤ ∑ j ∈ s, T.rel A (B j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, Finset.sum_empty, ← T.rel_inf_right A ⊤, inf_top_eq, Ari_102.MatrixSubspaces_1.rel_self]
  · intro j s hj ih
    rw [Finset.inf_insert, Finset.sum_insert hj]
    calc T.rel A (B j ⊓ s.inf B) ≤ T.rel A (A ⊓ B j) + T.rel (A ⊓ B j) (B j ⊓ s.inf B) :=
          Ari_102.MatrixSubspaces_1.rel_triangle_1 _ _ _ _
      _ ≤ T.rel A (B j) + T.rel A (s.inf B) := by
          gcongr
          · rw [T.rel_inf_right]
          · have h := Ari_102.MatrixSubspaces_1.rel_inf_le_2 _ A (s.inf B) (B j)
            rwa [inf_comm (s.inf B)] at h
      _ ≤ T.rel A (B j) + ∑ i ∈ s, T.rel A (B i) := by gcongr

theorem rel_map_le_of_subgroup_bound {T : Closed_1} {ι : Type} [Fintype ι] {n : T.Sub Unit} (hn : n ∈ T.L Unit)
    (e : Matrix Unit ι ℤ) {Γ Γ' : T.Sub ι} (h_loc_25132 : Γ' ≤ Γ) {s : ℝ} (hs : 0 ≤ s)
    (he : Γ' ≤ (T.exists_uniform_valuation_bound_of_is_algebraic s n).exi_108 e) :
    T.rel (Γ.map e) (T.exists_uniform_valuation_bound_of_is_algebraic s n) + T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 e) ≤ T.rel (Γ.map e) (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n) := by
  have twice_const_le : n ∈ T.C Unit := T.matrix_card_le Unit hn
  have hle : T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n ≤ T.exists_uniform_valuation_bound_of_is_algebraic s n := Closed_1.span_power_bound_antitone_1 (by linarith) twice_const_le
  have log_height_add_le_of_finrank_le := T.rel_add (A := Γ.map e) (B := Γ.map e ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s n) (C := Γ.map e ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n)
    (inf_le_inf_left _ hle) inf_le_left
  have shifted_commutator_sandwich_eq_zero : T.rel (Γ.map e ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s n) (Γ.map e ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n) =
      T.rel (Γ.map e ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s n) (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n) := by
    rw [← T.rel_inf_right (Γ.map e ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s n) (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n), inf_assoc, inf_eq_right.2 hle]
  rw [T.rel_inf_right, T.rel_inf_right, shifted_commutator_sandwich_eq_zero] at log_height_add_le_of_finrank_le
  rw [log_height_add_le_of_finrank_le, ← Ari_102.MatrixSubspaces_1.rel_map_eq_rel_preimage]
  gcongr
  exact Ari_102.MatrixSubspaces_1.rel_monotone_left _ (le_inf (int_102.Sub.map_monomial_1 e h_loc_25132) (int_102.Sub.map_le_iff_le_comap_2.2 he)) _

theorem local_lift_of_valuation_bound {P : ℕ} (hP : P.Prime) (h_loc_14065 : T.matrix_measure_condition P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) (G : GradedWittAction M) (v : ℤ) (J k : ℕ) {s : ℝ}
    (hw : (padicValNat P (pow_mul_factorial_pred P J) : ℝ) ≤ s) :
    ∑ j : Fin J, (local_component_lifting b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - local_component_lifting b n E G (k + J) (v + P * (j : ℕ)) s) ≤
      s * G.dg := by
  classical
  have hw0 : (0 : ℝ) ≤ (padicValNat P (pow_mul_factorial_pred P J) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := hw0.trans hw
  have twice_const_le : n ∈ T.C Unit := T.matrix_card_le Unit hn
  have h_mem_1388 : n.pow (Fin J) ∈ T.C (Fin J) := Closed_1.pow_mem_witt_evaluation_submodule twice_const_le
  have h_mem_1050 : n.pow (Fin J) ∈ T.L (Fin J) := Closed_1.pow_mem_of_trivial_reduction hn
  set Γ := mat_100 b n E (G.S (k + J)) with h_arg_3444
  have hΓ : Γ ∈ T.C (Fin (k + J)) := inf_truncation_mem b hn _
  have h_le_2719 : Γ ≤ n.pow (Fin (k + J)) := inf_le_left
  set V := integer_shift_matrix v P J J with h_arg_13208
  set real_polynomial_pair_set_condition := int_polynomial_coefficient_matrix (weighted_root_polynomial v P J) J (k + J) with h_arg_7578
  have h_loc_24243 : integer_shift_matrix v P J (k + J) = V * real_polynomial_pair_set_condition := weighted_root_matrix_factorization v P J k
  set Ps := T.exists_uniform_valuation_bound_of_is_algebraic s (n.pow (Fin J)) with h_arg_13
  set BinaryPolynomial_1 := T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) (n.pow (Fin J)) with h_arg_7471
  have h_mem_1481 : Ps ∈ T.C (Fin J) := T.iterate_mem_ratio_closure _ _ h_mem_1388
  have h_mem_1389 : BinaryPolynomial_1 ∈ T.C (Fin J) := T.iterate_mem_ratio_closure _ _ h_mem_1388
  have h_loc_14481 : Ps = (T.exists_uniform_valuation_bound_of_is_algebraic s n).pow (Fin J) := Closed_1.transform_pow s twice_const_le
  have h_le_2622 : BinaryPolynomial_1 = (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).pow (Fin J) := Closed_1.transform_pow (2 * s) twice_const_le
  set Γ' := Γ ⊓ Ps.exi_108 (integer_shift_matrix v P J (k + J)) with h_arg_6902
  set R := Γ.map real_polynomial_pair_set_condition with h_loc_18331
  have hR : R ∈ T.C (Fin J) := T.matrix_mem_1 real_polynomial_pair_set_condition Γ hΓ
  have h_loc_5131 : R ≤ n.pow (Fin J) := (int_102.Sub.map_monomial_1 real_polynomial_pair_set_condition h_le_2719).trans (int_102.Sub.map_pow_le_pow_1 real_polynomial_pair_set_condition n)
  set B := n.pow (Fin J) ⊓ Ps.exi_108 V with h_arg_4920
  have hB : B ∈ T.C (Fin J) := T.subspace_correspondence_inf_matrix V _ h_mem_1388 Ps h_mem_1481
  have h_loc_13832 : R ⊓ B ∈ T.C (Fin J) := (T.C (Fin J)).inf_mem hR hB
  have h_le_4264 : Ps ≤ B := le_inf (T.ackermann_iterate_bound s hs _ h_mem_1388)
    (int_102.Sub.map_le_iff_le_comap_2.1 (by rw [h_loc_14481]; exact int_102.Sub.map_pow_le_pow_1 V _))
  have hfin : T.rel (R ⊓ n.pow (Fin J)) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (Ari_102.FiniteMatrixIntegration.rel_ne_top_of_generic_fiberwise h_mem_1388 (Closed_1.transform_mem_of_mem s h_mem_1050)) ?_
    exact Ari_102.MatrixSubspaces_1.integral_criterion_of_unit_scaling _ inf_le_right h_le_4264
  set X := (R ⊓ B) ⊓ BinaryPolynomial_1.exi_108 V with h_loc_21112
  have hXC : X ∈ T.C (Fin J) := T.subspace_correspondence_inf_matrix V _ h_loc_13832 BinaryPolynomial_1 h_mem_1389
  have h_le_7895 : X ≤ Ps := by
    obtain ⟨L, hL⟩ := exists_scaled_left_inverse_1 v hP.pos J
    have hc : ((pow_mul_factorial_pred P J : ℕ) : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _)
    have h1 : X.map (((pow_mul_factorial_pred P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ)) ≤ BinaryPolynomial_1 := by
      rw [← hL, ← int_102.Sub.ring_map_comp_compatible]
      refine (int_102.Sub.map_monomial_1 L (int_102.Sub.map_le_iff_le_comap_2.2 inf_le_right)).trans ?_
      rw [h_le_2622]
      exact int_102.Sub.map_pow_le_pow_1 L _
    rw [h_loc_14065 X hXC _ hc] at h1
    have wed_100 : padicValInt P ((pow_mul_factorial_pred P J : ℕ) : ℤ) = padicValNat P (pow_mul_factorial_pred P J) :=
      padicValInt.of_nat
    rw [wed_100] at h1
    have e2 : BinaryPolynomial_1 = T.exists_uniform_valuation_bound_of_is_algebraic (padicValNat P (pow_mul_factorial_pred P J) : ℝ)
        (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s - padicValNat P (pow_mul_factorial_pred P J)) (n.pow (Fin J))) := by
      rw [h_arg_7471, ← Closed_1.matrix_pow_prod_add_single _ _ h_mem_1388]
      congr 1
      ring
    rw [e2, Closed_1.transform_le_transform_iff _ hXC (T.iterate_mem_ratio_closure _ _ h_mem_1388)] at h1
    exact h1.trans (Closed_1.span_power_bound_antitone_1 (by linarith) h_mem_1388)
  set ev : Fin J → Matrix Unit (Fin (k + J)) ℤ := fun j => binary_monomial_row ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) (k + J)
    with h_arg_4344
  have hsum : T.rel R Ps ≤ ∑ j : Fin J, T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j)) := by
    have is_unit_of_matrix_base_change : Γ'.map real_polynomial_pair_set_condition = R ⊓ B := by
      rw [h_arg_6902, h_loc_24243, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_inf_comap, h_arg_4920, ← inf_assoc, inf_eq_left.2 h_loc_5131]
    have h_loc_24777 : T.exists_uniform_valuation_bound_of_is_algebraic s B = Ps ⊓ BinaryPolynomial_1.exi_108 V := by
      rw [h_arg_4920, Closed_1.scale_inf_comap s V h_mem_1388 h_mem_1481, h_arg_13, h_arg_7471, ← Closed_1.matrix_pow_prod_add_single _ _ h_mem_1388, two_mul]
    calc T.rel R Ps = T.rel (R ⊓ n.pow (Fin J)) (T.exists_uniform_valuation_bound_of_is_algebraic s (n.pow (Fin J))) := by rw [inf_eq_left.2 h_loc_5131]
      _ ≤ T.rel (R ⊓ B) (T.exists_uniform_valuation_bound_of_is_algebraic s B) := rel_inf_scale_le hR hB h_mem_1388 inf_le_left hfin    hs
      _ = T.rel (R ⊓ B) (BinaryPolynomial_1.exi_108 V) := by
          refine Ari_102.MatrixSubspaces_1.rel_eq_of_inf_eq _ ?_
          rw [h_loc_24777]
          exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (le_inf inf_le_left (le_inf h_le_7895 inf_le_right))
      _ = T.rel Γ' ((BinaryPolynomial_1.exi_108 V).exi_108 real_polynomial_pair_set_condition) := by rw [← is_unit_of_matrix_base_change, Ari_102.MatrixSubspaces_1.rel_map_eq_rel_preimage]
      _ = T.rel Γ' (BinaryPolynomial_1.exi_108 (integer_shift_matrix v P J (k + J))) := by rw [int_102.Sub.matrix_pullback_comp, h_loc_24243]
      _ ≤ T.rel Γ' (Finset.univ.inf fun j => (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j)) := by
          refine Ari_102.MatrixSubspaces_1.rel_antitone_right_1 _ _ ?_
          rw [h_le_2622]
          exact progression_matrix_bound _ v P J (k + J) _ (fun j => Finset.inf_le (Finset.mem_univ   j))
      _ ≤ ∑ j : Fin J, T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j)) := rel_inf_le_sum _ _ _
  have exists_square_parameter_configuration : ∀ j : Fin J, T.rel (Γ.map (ev j)) (T.exists_uniform_valuation_bound_of_is_algebraic s n) + T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j)) ≤
      T.rel (Γ.map (ev j)) (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n) := fun j =>
    rel_map_le_of_subgroup_bound hn (ev j) inf_le_left hs
      (inf_le_right.trans (by rw [h_loc_14481]; exact monomial_row_progression_bound _ v P J (k + J) j))
  have h_loc_19764 : ∀ j : Fin J, ∀ t : ℝ, T.rel (Γ.map (ev j)) (T.exists_uniform_valuation_bound_of_is_algebraic t n) ≠ ⊤ := fun j t =>
    Ari_102.FiniteMatrixIntegration.rel_ne_top_of_generic_fiberwise (T.matrix_mem_1 _ _ hΓ) (Closed_1.transform_mem_of_mem t hn)
  have h_loc_22650 : ∀ j : Fin J, T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (h_loc_19764 j (2 * s)) (le_trans le_add_self (exists_square_parameter_configuration j))
  have h_loc_17422 : ∀ j : Fin J, (T.rel (Γ.map (ev j)) (T.exists_uniform_valuation_bound_of_is_algebraic s n)).toReal +
      (T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j))).toReal ≤ (T.rel (Γ.map (ev j)) (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n)).toReal := by
    intro j
    rw [← ENNReal.toReal_add (h_loc_19764 j s) (h_loc_22650 j)]
    exact ENNReal.toReal_mono (h_loc_19764 j _) (exists_square_parameter_configuration j)
  have h_mem_1513 : (T.rel R Ps).toReal ≤ ∑ j : Fin J, (T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => h_loc_22650 j)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => h_loc_22650 j)) hsum
  have h_loc_874 := graded_degree_defect_bound b hE hn hon h_loc_10796 G v hP.pos J k hs
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j : Fin J, local_component_lifting b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - local_component_lifting b n E G (k + J) (v + P * (j : ℕ)) s ≤
      s * G.rk - (T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j))).toReal := by
    intro j
    have h := h_loc_17422 j
    simp only [local_component_lifting, lam]
    rw [← h_arg_3444]
    change _ - (T.rel (Γ.map (ev j)) (T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n)).toReal - (s * G.rk - (T.rel (Γ.map (ev j)) (T.exists_uniform_valuation_bound_of_is_algebraic s n)).toReal) ≤ _
    linarith
  calc ∑ j : Fin J, (local_component_lifting b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - local_component_lifting b n E G (k + J) (v + P * (j : ℕ)) s)
      ≤ ∑ j : Fin J, (s * G.rk - (T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j))).toReal) := Finset.sum_le_sum fun j _ => exists_ad_nilpotent_eigenvector_of_row_pairings j
    _ = J * (s * G.rk) - ∑ j : Fin J, (T.rel Γ' ((T.exists_uniform_valuation_bound_of_is_algebraic (2 * s) n).exi_108 (ev j))).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ s * G.dg := by
        have : s * (J * G.rk - G.dg) ≤ (T.rel R Ps).toReal := h_loc_874
        nlinarith

end com_125.Field.NumberFieldPrimeSets
