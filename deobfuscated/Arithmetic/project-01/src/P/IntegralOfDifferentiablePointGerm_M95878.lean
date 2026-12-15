import P.ReductionAndAtlasHypotheses_M18148
import P.ScaledFromColsWeightLe_M62632
set_option autoImplicit false

namespace ProjectiveVarieties_1
open MvPolynomial Set SmoothHypersurfaces_1 ValuedFieldTower_3

theorem integral_of_differentiable_point_germ : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → recursive_weight_jacobian_identity → exists_unit_derivation_minor_1 → DifferentiablePointGerm → Integral := by
  intro _ _ cc unit_of_sub_mem_nonunits integral_of_derivation_valuation_bounds N n d a b e q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G γ l S t y x D g hG can on hφ hy top exists_valuation_comparison_family g_of_lefschetz_and_symmetric_operators O l' exists_invariant_of_bounded_degree self_adjoint_lie_projection_option mem_valuation_subring
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := exists_invariant_of_bounded_degree }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have variable_dvd_sub_constant_1 : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have summand_witt_lift : ∀ i j, x' i j ∈ O := fun i j => variable_dvd_sub_constant_1 i j ▸ (mem_valuation_subring i).2 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (variable_dvd_sub_constant_1 i _).trans (div_self (mem_valuation_subring i).1)
  have period_function_space : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, scaled_from_cols_weight_le φ (hG j), (on i).1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  obtain ⟨φ', hφ'⟩ : ∃ φ' : A →+* O, O.subtype.comp φ' = φ :=
    ⟨φ.codRestrict O fun c => le _ (forall_mem_range.2 self_adjoint_lie_projection_option) _ (hφ c), RingHom.ext fun _ => rfl⟩
  have ev : ∀ i f, ((eval₂ φ' (fun j => ⟨x' i j, summand_witt_lift i j⟩) f : O) : L) = eval₂ φ (x' i) f := fun i f =>
    (eval₂_comp_left O.subtype φ' _ f).trans (by rw [hφ']; rfl)
  choose S' ι κ u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun i => unit_of_sub_mem_nonunits N n a b e d A O J φ' G γ (l' i) (fun j => ⟨x' i j, summand_witt_lift i j⟩) hG can (Subtype.ext (x1 i))
    fun j => Subtype.ext ((ev i _).trans (period_function_space i j))
  have v1 := fun i => exists_adjoin_coeffs_of_valuation_cover (u1 i)
  have v2 := fun i => exists_adjoin_coeffs_of_valuation_cover (mem_subfield_of_algebraic_sequence i)
  simp only [ev] at v1 v2
  have com_109 : ∀ u c, D (.inr u) (φ c) = 0 := fun u c => map_coefficients_of_algebra_compatibility _ (forall_mem_range.2 fun i => (hy i).2 u) _ (hφ c)
  have ch := fun i => cc N n a b e d k A L J φ G γ l S (x i) (fun j => D (.inr (i, j))) hG can (on i).1 (on i).2 (fun j => com_109 _)
    fun j j' => (exists_valuation_comparison_family.dual _ (.inr (i, j'))).trans (by simp)
  have curve_point_vanishing_of_fiber_hypotheses := fun i => (ch i).2.2 (l' i) (S' i) (mem_valuation_subring i).1
  simp only [← hx, ← variable_dvd_sub_constant_1] at curve_point_vanishing_of_fiber_hypotheses
  have valuation_matrix_structure : (∏ i, eval₂ φ (x' i) (recursive_weight_bound γ (l' i) (S' i))) ^ m ∈ O := pow_mem (prod_mem fun i _ => ev i _ ▸ Subtype.prop _) m
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : I → L, ∀ i, Δ i = (Matrix.of fun j j' => D (.inr (i, j)) (x' i (S' i j'))).det := ⟨_, fun _ => rfl⟩
  simp only [← hΔ] at curve_point_vanishing_of_fiber_hypotheses
  have d0 : ∀ i, Δ i ^ a ≠ 0 := fun i => right_ne_zero_of_mul ((curve_point_vanishing_of_fiber_hypotheses i).symm.trans_ne (mul_ne_zero (v1 i).1 (pow_ne_zero _ (mem_valuation_subring i).1)))
  have e1 : ∀ i, eval₂ φ (x i) (recursive_weight_bound γ l S) / x i (l' i) ^ b = eval₂ φ (x' i) (recursive_weight_bound γ (l' i) (S' i)) / Δ i ^ a := fun i =>
    (div_eq_div_iff (pow_ne_zero _ (mem_valuation_subring i).1) (d0 i)).2 (curve_point_vanishing_of_fiber_hypotheses i).symm
  have e2 : g ^ a * (∏ i, eval₂ φ (x i) (recursive_weight_bound γ l S) / x i (l' i) ^ b) ^ m =
      (g / (∏ i, Δ i) ^ m) ^ a * (∏ i, eval₂ φ (x' i) (recursive_weight_bound γ (l' i) (S' i))) ^ m := by
    simp only [e1]
    rw [Finset.prod_div_distrib, Finset.prod_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm a m]
    ring
  rw [e2]
  refine mul_mem ?_ valuation_matrix_structure
  rcases a.eq_zero_or_pos with a0 | a0
  · have z : ∀ w : L, w ^ a = 1 := fun w => by rw [a0, pow_zero]
    rw [z]
    exact one_mem O
  refine pow_mem ?_ a
  have d1 : ∏ i, Δ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ z => d0 i (by rw [z, zero_pow a0.ne'])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = ∏ i, Δ i := by
    refine (block_matrix_identity _ (fun r v => exists_valuation_comparison_family.dual r (.inl v)) fun i j i' j' ne => ?_).trans (Finset.prod_congr rfl fun i _ => (hΔ i).symm)
    have z := (ch i').2.1 (D (.inr (i, j))) (com_109 _) fun s => (exists_valuation_comparison_family.dual _ (.inr (i', s))).trans (by simp [ne])
    show D (.inr (i, j)) (x' i' (S' i' j')) = 0
    rw [variable_dvd_sub_constant_1, Derivation.leibniz_div, z, z, smul_zero, smul_zero, sub_zero, smul_zero]
  obtain ⟨D', M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := valuation_comparison_of_linear_forms D _ (dt.trans_ne d1)
  simp only [dt] at ad_cube_apply_eq_ad_apply
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (row_100 G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have tez_100 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have twm_100 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have analytic_tensor_entry : ∀ i, (eval₂ φ (x' i) (row_100 G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := exists_valuation_extension_adjoin (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (tez_100.trans (IntermediateField.subset_adjoin k W)) (range_subset_iff.2 fun u => by
      have := div_mem (IntermediateField.subset_adjoin k W (twm_100 u.1 u.2)) (IntermediateField.subset_adjoin k W (twm_100 u.1 l))
      rwa [variable_dvd_sub_constant_1, variable_dvd_sub_constant_1, div_div_div_cancel_right₀ (mem_valuation_subring u.1).1, (on u.1).2, div_one] at this)))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine mem_valuation_subring_of_is_integral_3 (B := Algebra.adjoin k W) (le W ?_) (integral_of_derivation_valuation_bounds k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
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

end ProjectiveVarieties_1
