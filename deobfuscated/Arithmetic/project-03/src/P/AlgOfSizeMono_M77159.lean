module
public import P.JacobianSystem_M69832
public import P.SmoothHomogeneousFamily_M54617
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

theorem FramedConeData.coordinate_polynomial_mem_period_algebra (T : FramedConeData g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    aeval (fun l => derivation_minor_term T (Sum.inl l)) F = algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk F) := by
  rw [FramedConeData.map_coordinate_eq_period_fraction]
  have h : (aeval (fun l => derivation_minor_term T (Sum.inl l)) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] period_scalar_algebra g).toRingHom =
      (period_fraction_map g).comp T.ρ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 := eq_intCast ((aeval (fun l => derivation_minor_term T (Sum.inl l)) :
        MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] period_scalar_algebra g).toRingHom.comp C) r
      have h2 := eq_intCast (((period_fraction_map g).comp T.ρ).comp C) r
      simp only [RingHom.comp_apply] at h1 h2
      rw [h1, h2]
    · simp [derivation_minor_term]
      rfl
  exact RingHom.congr_fun h F

theorem FramedConeData.period_map_inverse_index_theta (T : FramedConeData g M) (c : Der_100 g M) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (X (Sum.inl (T.index_equiv_3.symm c)))) =
      period_algebra_map g (theta_constant M c) := by
  rw [FramedConeData.map_coordinate_eq_period_fraction, T.map_X_inl, Equiv.apply_symm_apply, period_fraction_map_algebra_map]

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) a b H H).1 hab hb, hz⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : Alg_102 b y 0 :=
  ⟨X none, X_ne_zero _, (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 b (X none) (X none)).1 hb
    ((bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 b (X none) (X none)).2.2.1 none), by simp⟩

open scoped Classical in
theorem exists_bounded_rank_polynomials {G : ℕ → ℕ} (hG : Num_100 G) (hA : polynomial_growth_condition_2 G) {s : ℕ} {T : FramedConeData g M}
    (hs : FramedConeSizeBound T s) (k : Fin T.r) (r : Der_100 g M) :
    ∃ (N' : ℕ) (U : Der_100 g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ), 0 < N' ∧ N' ≤ G^[2] s ∧
      (∀ c, Bounded_1 (G^[2] s) (U c)) ∧
      (N' : period_scalar_algebra g) * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) =
        ∑ c, algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (U c)) *
          (if rank_data_compatible c r then period_algebra_map g (theta_constant M c) else 0) := by
  classical
  obtain ⟨τ, _, y, hy, extended_function_family⟩ := hs.sized
  have hs1 : s ≤ G s := (Num_100.weight_lt_of_boundary_bound hG s).le
  have continuous_matrix_eq : 1 ≤ G s := by have := Num_100.add_two_le_majorant_1 hG s; omega
  set w : (T.cone.θ ⊕ T.cone.η) → period_scalar_algebra g := fun l => derivation_minor_term T (Sum.inl l) with h_arg_482
  have h_le_5071 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
    have h := extended_function_family.2.1
    simp only [Fintype.card_sum] at h ⊢
    omega
  have h_le_1152 : card (Der_100 g M) ≤ s := by
    have h := extended_function_family.2.1
    have hc : card (Der_100 g M) = card T.cone.θ := (Fintype.card_congr T.index_equiv_3).symm
    simp only [Fintype.card_sum] at h
    omega
  have hθ : ∀ c, period_algebra_map g (theta_constant M c) = w (Sum.inl (T.index_equiv_3.symm c)) := fun c => by
    rw [← FramedConeData.period_map_inverse_index_theta T c, ← FramedConeData.coordinate_polynomial_mem_period_algebra, aeval_X]
  have hw : (FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy).Inv_100 (G s) w :=
    ⟨extended_function_family.1.trans hs1, h_le_5071.trans hs1, fun l => alg_111 hs1 (extended_function_family.2.2 (Sum.inl l))⟩
  set v : Der_100 g M × Unit → period_scalar_algebra g :=
    fun p => if rank_data_compatible p.1 r then period_algebra_map g (theta_constant M p.1) else 0 with h_arg_13349
  have wed_100 : (FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy).Inv_100 (G s) v := by
    refine ⟨extended_function_family.1.trans hs1, by rw [Fintype.card_prod, Fintype.card_unit, mul_one]; omega, fun p => ?_⟩
    rw [h_arg_13349]
    dsimp only
    split_ifs
    · rw [hθ]
      exact alg_111 hs1 (extended_function_family.2.2 (Sum.inl _))
    · exact zero_alg_of_size _ continuous_matrix_eq
  set x : Unit → period_scalar_algebra g := fun _ => algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k))
    with h_arg_5451
  have hx : (FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy).Inv_100 (G s) x := by
    refine ⟨extended_function_family.1.trans hs1, by simp only [Fintype.card_unit]; exact continuous_matrix_eq, fun _ => ?_⟩
    refine (hA.1.1.2.1 (FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy) s (T.cone.θ ⊕ T.cone.η)).1 w _
      (fun l => extended_function_family.2.2 (Sum.inl l)) ⟨T.ch k, 1, hs.filtered_piece_le_homogeneous_image.2.2.1 k, ?_, by simp, ?_⟩
    · exact (bombieri_lang_height_conjecture_holds_1 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) s s 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · rw [map_one, one_mul, h_arg_482, FramedConeData.coordinate_polynomial_mem_period_algebra]
  set t₀ : Der_100 g 2 := (fun j => ⟨(r.1 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩,
    fun j => ⟨(r.2 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩) with ht₀
  have trace_bound_of_entry_bounds : ∀ σ : Der_100 g 2 → Der_100 g M, derivation_index_compatibility σ → rank_data_compatible (σ t₀) r :=
    fun σ hσ j => ⟨(hσ t₀ j).1, (hσ t₀ j).2⟩
  obtain ⟨hlo_116, h_le_508, hρ⟩ := T.exists_integer_weights k
  set R : (Der_100 g 2 → Der_100 g M) → period_scalar_algebra g :=
    fun σ => ∏ t ∈ Finset.univ.erase t₀, period_algebra_map g (theta_constant M (σ t)) with h_arg_11316
  set h_loc_19056 : Der_100 g M → period_scalar_algebra g :=
    fun c => ∑ σ, if σ t₀ = c then (hlo_116 σ : period_scalar_algebra g) * R σ else 0 with h_arg_13685
  have h_mem_1542 : ∀ c, period_algebra_map g (theta_constant M c) ∈ rat_adjoin_range w := fun c => by
    rw [hθ]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hmem : ∀ c, h_loc_19056 c ∈ rat_adjoin_range w := fun c => by
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.prod_mem _ fun t _ => h_mem_1542 _)
    · exact Subalgebra.zero_mem _
  have h_loc_17490 : x () = ∑ c, h_loc_19056 c * v (c, ()) := by
    have h1 : x () = ∑ σ, (hlo_116 σ : period_scalar_algebra g) * ∏ t, period_algebra_map g (theta_constant M (σ t)) := by
      rw [h_arg_5451]
      dsimp only
      rw [FramedConeData.map_coordinate_eq_period_fraction]
      refine ((congrArg (period_fraction_map g) hρ).trans
        (period_algebra_map_sum hlo_116 fun σ => (rank_reindex_matrix M σ).1)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_intCast, rank_reindex_matrix]
      simp [map_prod]
    rw [h1, h_arg_13685]
    dsimp only
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h0 : hlo_116 σ = 0
    · simp [h0]
    · rw [h_arg_13349]
      dsimp only
      simp only [trace_bound_of_entry_bounds σ (h_le_508 σ h0), ↓reduceIte]
      rw [h_arg_11316]
      dsimp only
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  obtain ⟨N', a, hpos, hle, noe_100, heq⟩ := hA.2.2.2.1 (FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy) (G s)
    (T.cone.θ ⊕ T.cone.η) (Der_100 g M) Unit w v x hw wed_100 hx (by omega)
    ⟨fun c => ⟨h_loc_19056 c, hmem c⟩, fun _ => h_loc_17490⟩
  refine ⟨N', a, hpos, hle, noe_100, ?_⟩
  have h := heq ()
  rw [h_arg_5451] at h
  dsimp only at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h_arg_482, FramedConeData.coordinate_polynomial_mem_period_algebra]

end w_arith.AbelianHeights_1.PolynomialRelations_11
