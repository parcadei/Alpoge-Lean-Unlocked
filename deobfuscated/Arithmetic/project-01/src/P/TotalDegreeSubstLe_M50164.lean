import P.IterateLeSizeAddMul_M49288
import P.EtaleSolution_M27190

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial NumberField w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.One w_arith.One.trace_bound_reduction w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

private theorem total_degree_subst_le_2 {γ ι F : Type} [Field F] (c : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem trace_bound_reduction_holds : trace_bound_reduction := by
  intro local_log_height exists_bihomogeneous_coordinates gate F _ _ K k L Q s r 𝓛 c x V A J hk h_le_3510 hs hr hK hs' size h_loc_14065 blo_104 hsum h_loc_4271
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : hom_congruence_of_trace_nondegenerate (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ polynomial_degree_bound_3 K k L :=
    (iterate_le_size_add_mul exists_bihomogeneous_coordinates l _ _ (le_trans (by omega) (action_bound_le L K l))).trans
      (tower_monotone (le_trans (Nat.le_add_right _ 2) (hl ▸ uni_113 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40) (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (total_degree_subst_le_2 _ _).trans (size.2.2 i).1) (hl ▸ dyadic_arithmetic_bound K k L h_le_3510) hl.ge le_rfl
    size h_loc_14065
  generalize hom_congruence_of_trace_nondegenerate (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ polynomial_degree_bound_3 K k L = κ at le blo_104 ⊢
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, Med_100 x A (Fin.elim0 : Matrix (Fin 0) _ F) q := fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => h_loc_14065.exists_log_in_span i j, Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := exists_theta_mem_mul_with_smul_identity i
      simp [Matrix.vecMul, dotProduct, h_loc_14065.exists_log_in_span]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [translated_modular_norm.lie_hom_of_commutator, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ height_1 c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (local_log_height F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le) (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) blo_104) hsum h_loc_4271
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective exists_theta_mem_mul_with_smul_identity α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end w_arith.RelativeForm_1
