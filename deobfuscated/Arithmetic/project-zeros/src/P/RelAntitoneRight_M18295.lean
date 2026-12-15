module

public import P.RelEqMapAddKernel_M41945

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimeMatrixPolynomials

open Ari_102 Ari_102.DenseRationalPlaceSystem Matrix
open scoped ENNReal

variable {A : DenseRationalPlaceSystem} {ι J κ : Type} [Fintype ι] [Fintype J] [Fintype κ] [DecidableEq ι] [DecidableEq J]

theorem selection_mul_transpose (v : J) :
    complexity_select_option ℤ (fun i : ι => (i, v)) * (complexity_select_option ℤ (fun i : ι => (i, v)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, v)]
  · by_cases h : i = i' <;> simp [complexity_select_option, Matrix.transpose_apply, h]
  · intro b _ hb
    simp [complexity_select_option, Matrix.transpose_apply, hb]
  · simp

theorem cast_int_matrix_smul_1 (c : ℤ) (t : Matrix κ ι ℤ) : cast_int_matrix ℚ (c • t) = (c : ℚ) • cast_int_matrix ℚ t := by
  ext i j
  simp [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply]

theorem cast_complexity_matrix {μ : Type} (f : μ → ι) : cast_int_matrix ℚ (complexity_select_option ℤ f) = complexity_select_option ℚ f := by
  ext i j
  by_cases h : j = f i <;> simp [cast_int_matrix, complexity_select_option, h]

theorem cast_int_matrix_mul_4 {μ : Type} (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    cast_int_matrix ℚ (s * t) = cast_int_matrix ℚ s * cast_int_matrix ℚ t := by
  ext i j
  simp [cast_int_matrix, Matrix.mul_apply]

theorem map_scaled_coordinate_le (c : ℤ) (v : J) (T : J → A.M.Sub ι) :
    (int_102.Sub.wei_100 T).map (cast_int_matrix ℚ (c • complexity_select_option ℤ (fun i : ι => (i, v)))) ≤ T v := by
  rw [cast_int_matrix_smul_1, cast_complexity_matrix, int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  rw [matrix_action_smul, action_select_eq_comp]
  exact (T v).1.smul_mem _ (int_102.Sub.mem_weighted_product_iff.1 hx v)

theorem transpose_le_weighted_product (v : J) (T : J → A.M.Sub ι) :
    (T v).map (cast_int_matrix ℚ (complexity_select_option ℤ (fun i : ι => (i, v)))ᵀ) ≤ int_102.Sub.wei_100 T := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  refine int_102.Sub.mem_weighted_product_iff.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [binary_map_apply_eq_sum, Finset.sum_eq_single i]
    · simp [cast_int_matrix, complexity_select_option, Matrix.transpose_apply, Matrix.map_apply]
    · intro b _ hb
      simp [cast_int_matrix, complexity_select_option, Matrix.transpose_apply, Matrix.map_apply, Ne.symm hb]
    · simp
  · have h0 : (fun i => arithmeticAction_1 A.M.W (cast_int_matrix ℚ (complexity_select_option ℤ (fun i : ι => (i, v)))ᵀ) x (i, j)) = 0 := by
      funext i
      rw [binary_map_apply_eq_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [cast_int_matrix, complexity_select_option, Matrix.transpose_apply, Matrix.map_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem map_product_comparison (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0) (v : J)
    (hQ : Q * P = c • complexity_select_option ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) :
    (int_102.Sub.wei_100 T).map (cast_int_matrix ℚ P) ⊓ (T' v).exi_108 (cast_int_matrix ℚ Q) ≤ (int_102.Sub.wei_100 T').map (cast_int_matrix ℚ P) := by
  rw [int_102.Sub.le_iff_pointwise]
  intro y hy
  rw [int_102.Sub.inf_val, Submodule.mem_inf] at hy
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy1
  refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, ?_, rfl⟩
  have h2 := int_102.Sub.mem_matrix_preimage_iff.1 hy2
  rw [← matrix_mul_action_eq_comp_apply, ← cast_int_matrix_mul_4, hQ, cast_int_matrix_smul_1, cast_complexity_matrix, matrix_action_smul, action_select_eq_comp] at h2
  have h_loc_4405 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h3 : x ∘ (fun i : ι => (i, v)) ∈ (T' v).1 := by
    have h4 := (T' v).1.smul_mem ((c : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ h_loc_4405, one_smul] at h4
  refine int_102.Sub.mem_weighted_product_iff.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    exact h3
  · rw [hoff j hj]
    exact int_102.Sub.mem_weighted_product_iff.1 hx j

theorem mem_sup_submodule_iff {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p q : Submodule R N}
    {x : N} : x ∈ p ⊔ q ↔ ∃ y ∈ p, ∃ z ∈ q, y + z = x :=
  Submodule.mem_sup

theorem sub_mem_submodule {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p : Submodule R N} {x y : N}
    (hx : x ∈ p) (hy : y ∈ p) : x - y ∈ p :=
  p.sub_mem hx hy

theorem rel_monotone_left (T : Closed_1) {U U' V : T.Sub ι} (h : U ≤ U') : T.rel U V ≤ T.rel U' V := by
  have h1 := RelativeSubmoduleMeasure.rel_inf_le_2 _ U' V U
  rwa [inf_eq_right.2 h, inf_comm, T.rel_inf_right] at h1

theorem rel_antitone_right_1 (T : Closed_1) {U V V' : T.Sub ι} (h : V ≤ V') : T.rel U V' ≤ T.rel U V := by
  calc T.rel U V' ≤ T.rel U V + T.rel V V' := RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
    _ = T.rel U V := by rw [T.ree_100 h, add_zero]

theorem map_product_mono_at (ℓ : Nat.Primes) (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0)
    (v : J) (hQ : Q * P = c • complexity_select_option ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.local_matrix_error ℓ P (int_102.Sub.wei_100 T) ≤ A.local_matrix_error ℓ P (int_102.Sub.wei_100 T') +
      ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (Fin_101.eta_100 (T v) - Fin_101.eta_100 (T' v))) := by
  classical
  have h_loc_10516 : int_102.Sub.wei_100 T' ≤ int_102.Sub.wei_100 T := int_102.Sub.weighted_product_mono fun w => by
    by_cases hw : w = v
    · subst hw
      exact hle
    · rw [hoff w hw]
  set relation_witness_compatible := (A.pl ℓ).T with hme_102
  set X := A.disjoint_average_norm_dist_bounds ℓ ((int_102.Sub.wei_100 T).map (cast_int_matrix ℚ P)) with hX
  set X' := A.disjoint_average_norm_dist_bounds ℓ ((int_102.Sub.wei_100 T').map (cast_int_matrix ℚ P)) with hX'
  set vector_submodule_of_matrix := (A.disjoint_average_norm_dist_bounds ℓ (int_102.Sub.wei_100 T)).map P with hB1
  set h_le_5021 := (A.disjoint_average_norm_dist_bounds ℓ (int_102.Sub.wei_100 T')).map P with h_loc_20682
  set C := A.disjoint_average_norm_dist_bounds ℓ (T' v) with hC
  set lift_residue_array := A.disjoint_average_norm_dist_bounds ℓ (T v) with h_lt_1271
  set D := vector_submodule_of_matrix.map Q ⊔ C with hD
  have h_le_1092 : vector_submodule_of_matrix ≤ X := A.local_subspace_map ℓ P _
  have h_le_1040 : h_le_5021 ≤ vector_submodule_of_matrix := int_102.Sub.map_monomial_1 P ((A.disjoint_average_norm_dist_bounds ℓ).monotone h_loc_10516)
  have h2 : relation_witness_compatible.rel (vector_submodule_of_matrix ⊔ X') vector_submodule_of_matrix ≤ relation_witness_compatible.rel X' h_le_5021 := by
    have e1 : relation_witness_compatible.rel (vector_submodule_of_matrix ⊔ X') vector_submodule_of_matrix = relation_witness_compatible.rel X' vector_submodule_of_matrix := by
      have h := relation_witness_compatible.rel_map (1 : Matrix κ κ ℤ) X' vector_submodule_of_matrix
      rw [int_102.Sub.map_one_1, int_102.Sub.comap_valuation_eq_one_iff_3] at h
      rw [sup_comm]
      exact h
    rw [e1]
    exact rel_antitone_right_1 relation_witness_compatible h_le_1040
  have hlo_102 : X ⊓ D.exi_108 Q ≤ vector_submodule_of_matrix ⊔ X' := by
    rw [int_102.Sub.le_iff_pointwise]
    intro x hx
    rw [int_102.Sub.inf_val] at hx
    obtain ⟨h_loc_23044, hxD⟩ := hx
    have h_mem_1651 := int_102.Sub.mem_matrix_preimage_iff.1 hxD
    rw [hD, int_102.Sub.val_sup_1] at h_mem_1651
    obtain ⟨y, hy, z, hz, hyz⟩ := (mem_sup_submodule_iff _).1 h_mem_1651
    obtain ⟨b, hb, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
    have hxb : x - b ∈ (X ⊓ C.exi_108 Q).1 := by
      rw [int_102.Sub.inf_val]
      refine ⟨sub_mem_submodule _ h_loc_23044 (int_102.Sub.le_iff_pointwise.1 h_le_1092 hb), ?_⟩
      refine int_102.Sub.mem_matrix_preimage_iff.2 ?_
      rw [map_sub]
      convert hz using 1
      rw [← hyz]
      abel
    have hXC : X ⊓ C.exi_108 Q ≤ X' := by
      rw [hX, hC, ← A.local_lattice_map_eq_inf ℓ Q]
      exact (A.disjoint_average_norm_dist_bounds ℓ).monotone (map_product_comparison P Q hc v hQ T T' hoff)
    rw [int_102.Sub.val_sup_1]
    exact (mem_sup_submodule_iff _).2 ⟨b, hb, x - b, int_102.Sub.le_iff_pointwise.1 hXC hxb, by abel⟩
  have h_le_4018 : C ≤ lift_residue_array := (A.disjoint_average_norm_dist_bounds ℓ).monotone hle
  have h_le_503 : X.map Q ≤ lift_residue_array := by
    refine (A.local_subspace_map ℓ Q _).trans ?_
    rw [int_102.Sub.ring_map_comp_compatible, ← cast_int_matrix_mul_4, hQ]
    exact (A.disjoint_average_norm_dist_bounds ℓ).monotone (map_scaled_coordinate_le c v T)
  have h_le_593 : vector_submodule_of_matrix.map Q ≤ lift_residue_array := by
    rw [hB1, int_102.Sub.ring_map_comp_compatible, hQ]
    exact (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone (map_scaled_coordinate_le c v T))
  have h_mem_2170 : lift_residue_array ∈ relation_witness_compatible.C ι := (A.prime_congruence_1 ℓ (T v)).1.1
  have h_loc_12429 : C ∈ relation_witness_compatible.C ι := (A.prime_congruence_1 ℓ (T' v)).1.1
  have hE : relation_witness_compatible.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ c) lift_residue_array ≤ vector_submodule_of_matrix.map Q := by
    rw [← A.exists_monic_annihilator_of_commute ℓ lift_residue_array h_mem_2170 c hc]
    have hm : c • (1 : Matrix ι ι ℤ) = Q * (P * (complexity_select_option ℤ (fun i : ι => (i, v)))ᵀ) := by
      rw [← Matrix.mul_assoc, hQ, Matrix.smul_mul, selection_mul_transpose]
    rw [hm, ← int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.ring_map_comp_compatible]
    refine int_102.Sub.map_monomial_1 Q (int_102.Sub.map_monomial_1 P ?_)
    exact (A.local_subspace_map ℓ _ _).trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone (transpose_le_weighted_product v T))
  have h3 : relation_witness_compatible.rel X (vector_submodule_of_matrix ⊔ X') ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (Fin_101.eta_100 (T v) - Fin_101.eta_100 (T' v))) := by
    calc relation_witness_compatible.rel X (vector_submodule_of_matrix ⊔ X') ≤ relation_witness_compatible.rel X (X ⊓ D.exi_108 Q) := rel_antitone_right_1 relation_witness_compatible hlo_102
      _ = relation_witness_compatible.rel X (D.exi_108 Q) := relation_witness_compatible.rel_inf_right X _
      _ = relation_witness_compatible.rel (X.map Q ⊔ D) D := (relation_witness_compatible.rel_map Q X D).symm
      _ ≤ relation_witness_compatible.rel lift_residue_array D := rel_monotone_left relation_witness_compatible (sup_le h_le_503 (sup_le h_le_593 h_le_4018))
      _ ≤ relation_witness_compatible.rel lift_residue_array (C ⊔ relation_witness_compatible.exists_uniform_valuation_bound_of_is_algebraic (padicValInt ℓ c) lift_residue_array) :=
          rel_antitone_right_1 relation_witness_compatible (by rw [sup_comm, hD]; exact sup_le_sup_right hE C)
      _ ≤ (padicValInt ℓ c : ℝ≥0∞) * relation_witness_compatible.rel lift_residue_array (C ⊔ relation_witness_compatible.exists_uniform_valuation_bound_of_is_algebraic 1 lift_residue_array) := ExtendedRiemannHypothesis_1.AdicLiftingConditions.relative_power_bound_1 relation_witness_compatible h_loc_12429 h_mem_2170 h_le_4018 _
      _ = (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (relation_witness_compatible.exi_111 lift_residue_array - relation_witness_compatible.exi_111 C) := by
          rw [ExtendedRiemannHypothesis_1.AdicLiftingConditions.relative_rank_difference relation_witness_compatible (A.prime_congruence_1 ℓ (T' v)).1 (A.prime_congruence_1 ℓ (T v)).1 h_le_4018]
      _ = ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (Fin_101.eta_100 (T v) - Fin_101.eta_100 (T' v))) := by
          rw [(A.prime_congruence_1 ℓ (T v)).2, (A.prime_congruence_1 ℓ (T' v)).2, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  show relation_witness_compatible.rel X vector_submodule_of_matrix ≤ relation_witness_compatible.rel X' h_le_5021 + _
  calc relation_witness_compatible.rel X vector_submodule_of_matrix ≤ relation_witness_compatible.rel X (vector_submodule_of_matrix ⊔ X') + relation_witness_compatible.rel (vector_submodule_of_matrix ⊔ X') vector_submodule_of_matrix := RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
    _ ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (Fin_101.eta_100 (T v) - Fin_101.eta_100 (T' v))) + relation_witness_compatible.rel X' h_le_5021 :=
        add_le_add h3 h2
    _ = _ := add_comm _ _

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PrimeMatrixPolynomials
