import P.IntegralValuationPresentation_M93984
import P.ScaledFromColsWeightLe_M62632
import P.ExistsAdjoinCoeffsOfValuationCover_M73521
set_option autoImplicit false

namespace ProjectiveVarieties_1.B
open MvPolynomial Set SmoothHypersurfaces_1 ValuedFieldTower_3

theorem intermediate_field_of_arithmetic_atlas : ArithmeticAtlasHypotheses → valuation_bound_condition_5 := by
  intro o N n d q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G t η y x D g hG on hφ hy top exists_valuation_comparison_family g_of_lefschetz_and_symmetric_operators O exists_invariant_of_bounded_degree self_adjoint_lie_projection_option l' S' ι κ mem_valuation_subring
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := exists_invariant_of_bounded_degree }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have variable_dvd_sub_constant_1 : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have summand_witt_lift : ∀ i j, x' i j ∈ O := fun i j => variable_dvd_sub_constant_1 i j ▸ (mem_valuation_subring i).2.2.1 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (variable_dvd_sub_constant_1 i _).trans (div_self (mem_valuation_subring i).2.1)
  have period_function_space : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, scaled_from_cols_weight_le φ (hG j), (on i).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  have real_coordinates : ∀ i j j', x i j / x i j' = x' i j / x' i j' := fun i j j' => by rw [variable_dvd_sub_constant_1, variable_dvd_sub_constant_1, div_div_div_cancel_right₀ (mem_valuation_subring i).2.1]
  have triple_sub_one_mul_eq_zero := fun i => (mem_valuation_subring i).1
  have v2 := fun i => maximal_valuation_difference.exists_adjoin_coeffs_of_valuation_cover (mem_valuation_subring i).2.2.2
  simp only [← hx] at v2
  simp only [← variable_dvd_sub_constant_1]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : L, Δ = (Matrix.of fun u v : I × Fin n => D (.inr u) (x' v.1 (S' v.1 v.2))).det := ⟨_, rfl⟩
  rw [← hΔ]
  have d1 : Δ ≠ 0 := hΔ.trans_ne (maximal_valuation_difference.derivation_matrix_rank_criterion (fun u => D (.inr u)) (η := η) (z := fun v : I × Fin n => x' v.1 (S' v.1 v.2))
    (fun a b => (exists_valuation_comparison_family.dual (.inr a) (.inr b)).trans (by simp)) fun δ p s => by
      have a : ∀ i, δ (y i) = 0 := fun i => p _ (hy i).2
      have b : ∀ i j, δ (x' i j) = 0 := fun i => maximal_valuation_difference.derivation_constraint_of_nonsingular_jacobian δ φ (fun c => map_coefficients_of_algebra_compatibility _ (forall_mem_range.2 a) _ (hφ c)) (fun j => G (ι i j)) (κ i) (fun j => period_function_space i _) (v2 i).1 fun j h => by
        by_cases eventually_eq_of_equal_invariants : j = l' i
        · rw [eventually_eq_of_equal_invariants, x1, Derivation.map_one_eq_zero]
        · obtain ⟨r, rfl⟩ := not_not.1 fun u => h ((triple_sub_one_mul_eq_zero i j).2 ⟨eventually_eq_of_equal_invariants, u⟩)
          exact s (i, r)
      refine maximal_valuation_difference.derivation_zero_of_zero_on_generators δ top ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, j, j', rfl⟩)
      · exact a i
      · rw [real_coordinates, Derivation.leibniz_div, b, b, smul_zero, smul_zero, sub_zero, smul_zero])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = Δ :=
    (maximal_valuation_difference.block_matrix_identity _ fun r v => exists_valuation_comparison_family.dual r (.inl v)).trans hΔ.symm
  refine maximal_valuation_difference.fin d1 ?_
  obtain ⟨D', M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := valuation_comparison_of_linear_forms D _ (dt.trans_ne d1)
  simp only [dt] at ad_cube_apply_eq_ad_apply
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (row_100 G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have tez_100 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have twm_100 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have analytic_tensor_entry : ∀ i, (eval₂ φ (x' i) (row_100 G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := exists_valuation_extension_adjoin (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (tez_100.trans (IntermediateField.subset_adjoin k W)) (by
      rintro _ ⟨i, j, j', rfl⟩
      rw [real_coordinates]
      exact div_mem (IntermediateField.subset_adjoin k W (twm_100 i j)) (IntermediateField.subset_adjoin k W (twm_100 i j')))))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine mem_valuation_subring_of_is_integral_3 (B := Algebra.adjoin k W) (le W ?_) (o.integral_of_derivation_valuation_bounds k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
    (finite_range _), rfl⟩) _ D' m _ (fun r => trace_span_of_paired_scalars _ Algebra.subset_adjoin ?_) fun O' bounded_complexity_of_uniform_implication => ?_)
  · rw [hW]
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩)
    exacts [self_adjoint_lie_projection_option i, summand_witt_lift _ _, (v2 i).2]
  · have exists_gl_of_dyadic_inverse : ∀ i, D' r (y i) ∈ Algebra.adjoin k W := fun i => by
      rw [m1]
      refine sum_mem fun c _ => ?_
      rcases c with u | u
      · have : M r (.inl u) = D' r (t u) := by
          have du : ∀ s, D s (t u) = if s = .inl u then 1 else 0 := fun s => exists_valuation_comparison_family.dual s (.inl u)
          simp only [m1, du, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        refine mul_mem ?_ (Algebra.adjoin_mono tez_100 ((hy i).1 u))
        rw [this.trans (dot_product_singleton_words r (.inl u))]
        exact ite _
      · rw [(hy i).2, mul_zero]
        exact zero_mem _
    have valuation_specialization_of_integral_generator := fun i => completion_limit_of_lie_relations (D' r) (B := Algebra.adjoin k W) φ (fun c => Algebra.adjoin_mono tez_100 (hφ c))
      (fun c => trace_span_of_paired_scalars _ (tez_100.trans Algebra.subset_adjoin) (forall_mem_range.2 exists_gl_of_dyadic_inverse) _ (hφ c)) (fun j => Algebra.subset_adjoin (twm_100 i j))
      (fun j => G (ι i j)) (κ i) (fun j => period_function_space i _) rfl (v2 i).1 (Algebra.subset_adjoin (analytic_tensor_entry i)) fun j h => by
        by_cases eventually_eq_of_equal_invariants : j = l' i
        · rw [eventually_eq_of_equal_invariants, x1, Derivation.map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨s, rfl⟩ := not_not.1 fun u => h ((triple_sub_one_mul_eq_zero i j).2 ⟨eventually_eq_of_equal_invariants, u⟩)
          rw [show D' r (x' i (S' i s)) = _ from dot_product_singleton_words r (.inr (i, s))]
          exact ite _
    intro w hw
    rw [hW] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩
    exacts [exists_gl_of_dyadic_inverse i, (valuation_specialization_of_integral_generator _).1 _, (valuation_specialization_of_integral_generator i).2]
  · obtain ⟨u, mu, v⟩ := g_of_lefschetz_and_symmetric_operators O' bounded_complexity_of_uniform_implication
    refine ⟨u, mu, ?_⟩
    rw [ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.eval_complexity_bound, ad_cube_apply_eq_ad_apply, map_mul, mul_pow, one_mul] at v
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 d1)) m), mul_comm]
    exact v

end ProjectiveVarieties_1.B
