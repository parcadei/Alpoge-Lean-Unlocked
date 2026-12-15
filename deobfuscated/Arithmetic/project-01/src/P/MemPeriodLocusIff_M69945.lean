import P.IsForm_M77845
import P.FourfoldPeriodMatrix_M02511
import P.ApproximateTranslationWeightBound_M48846
import P.ThetaBoundSq_M42647

namespace NumberFieldEmbeddings_1

open Matrix NumberField Module IdealMatrices int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

theorem mem_period_locus_iff {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ period_subgroup_locus (fourfold_period_matrix Ω) ↔ ∃ m : _ → ℤ, v = fourfold_period_matrix_1 Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (fourfold_period_matrix Ω) 1 = (fourfold_period_matrix_1 Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, fourfold_period_matrix, four_block_equiv_1, fourfold_period_matrix_1, blockDiagonal_apply, blockDiagonal'_apply, one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (fourfold_period_matrix Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

theorem exists_period_lattice_data {n b M : ℕ} (hM : M ≠ 0) (h_loc_9582 : 8 ∣ M) (hn : n ≤ b) (hb : M ≤ b) :
    abelian_model_condition n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      ComplexArithmetic.K.Adj_101 W → (∀ z, z ∈ period_subgroup_locus W ↔ T z ∈ Λ) → ∃ (L : Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData g M L), z.Ω = W ∧
        finrank ℚ L ≤ number_field_degree_bound b ∧
          Real.log |(discr L : ℝ)| ≤ (towerConst_1 (number_field_degree_bound b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u hK hA good x W T hW exists_kernel_vector_or_bounded_multiplier
  obtain ⟨S, out, size⟩ := approximate_translation_weight_bound K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((exists_kernel_vector_or_bounded_multiplier z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (exists_kernel_vector_or_bounded_multiplier _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (hK.1.trans hn) (hA.trans hn) hM hb h_loc_9582
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.bounded_doubled_coordinates one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.affine_lie_morphism_of_torsion_fixed one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, scaled_ball_mean_le_integral.trans (discriminant_factorial_bounds hK size).2⟩

theorem number_field_matrix_of_computable (h : computable_matrix_condition_1) : arithmetic_matrix_condition_14 := by
  obtain ⟨H, hH, h⟩ := h
  have := computable_number_field_degree_bound
  refine ⟨fun s => number_field_degree_bound_5 (H s + s) * (H s * (H s).factorial + H s + 1), by fun_prop,
    fun n M hM h_loc_9582 K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, factor, k⟩ := h (n + M) K A σ U t u ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩
    (hA.trans le_self_add) (fun w E c => good w E (by omega)) x
  obtain ⟨Λ, p, T, hT⟩ := k _ (exists_period_lattice_data (b := H (n + M) + (n + M)) hM h_loc_9582 le_self_add (by omega))
  refine ⟨Ω, factor, fun W ⟨hW, N, hN, exists_kernel_vector_or_bounded_multiplier⟩ => ?_⟩
  obtain ⟨L, _, z, e, deg, scaled_ball_mean_le_integral⟩ := p W ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hW fun z => by
      rw [exists_kernel_vector_or_bounded_multiplier, ← mem_period_locus_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  exact ⟨L, inferInstance, z, e, (deg.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    scaled_ball_mean_le_integral.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

end NumberFieldEmbeddings_1
