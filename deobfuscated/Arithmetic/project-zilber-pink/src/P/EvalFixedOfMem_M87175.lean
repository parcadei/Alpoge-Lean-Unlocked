import P.WeightedMonomialMem_M87958
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.dist_le_of_observable_family_close.T finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

theorem exists_locally_fixed_element {c : ℂ} (h : IsAlgebraic ℚ c) : eventual_valuation_property fun _ V => c ∈ V ∧ ∀ σ : ℂ ≃+* ℂ, V.valuation (σ c - c) < 1 → σ c = c := by
  obtain ⟨P, n, e⟩ := id h
  refine algebraic_adjoin_of_subset (eventual_valuation_and_1 (den h) (eventual_valuation_forall fun d : P.rootSet ℂ => den (((isAlgebraic_of_mem_rootSet d.2).sub h).inv))) fun _ V k => ⟨k.1, fun σ l =>
    sub_eq_zero.1 (((norm_lt_one_iff_mem_of_fraction V).1 l).resolve_right fun z => z (k.2 ⟨σ c, (Polynomial.mem_rootSet_of_ne n).2 ?_⟩))⟩
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom c P).trans (by rw [e, map_zero])
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {x : T.X} {k : IntermediateField ℚ ℂ}
theorem weighted_bounds_of_iterated_estimate (h : m.cartier_image_condition k x) (f : T.R) : IsAlgebraic k (T.ev x f) := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ integralClosure k ℂ := m.generated_subring_le (S := (integralClosure k ℂ).toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show IsIntegral k (T.ev x _) from (T.ev x).commutes c ▸ (mem_algebraicClosure_iff'.1 c.2).tower_top)
    fun i => isIntegral_algebraMap (x := (⟨_, h i⟩ : k))
  exact (isIntegral_trans (A := integralClosure k ℂ) _ ((m.is_integral_over_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict _ fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl)).isAlgebraic
theorem eval_fixed_of_mem {f : T.R} (h : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) : eventual_valuation_property fun _ V => ∀ x (σ : ℂ ≃+* ℂ), (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a) < 1) →
    (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) → σ (T.ev x f) = T.ev x f := by
  refine algebraic_adjoin_of_subset (subring_mem_of_generators m (fun V => ⨅ s : {s : T.X × (ℂ ≃+* ℂ) // (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (s.2 a - a) < 1) ∧
    ∀ i, s.2 (T.ev s.1 (m.z i)) = T.ev s.1 (m.z i)}, (s.1.2.toRingHom.comp (T.ev s.1.1 : T.R →+* ℂ)).eqLocus (T.ev s.1.1))
    (fun c => algebraic_adjoin_of_subset (exists_locally_fixed_element (mem_algebraicClosure_iff.1 c.2)) fun _ V k => Subring.mem_iInf.2 fun s => ?_)
    (fun V i => Subring.mem_iInf.2 fun s => s.2.2 i) h) fun _ V k x σ a b => Subring.mem_iInf.1 k ⟨(x, σ), a, b⟩
  change s.1.2 (T.ev _ _) = T.ev _ _
  rw [AlgHom.commutes]
  exact k.2 _ (s.2.1 _ k.1 (mem_algebraicClosure_iff.1 c.2))

theorem exists_uniform_power_kernel_bound (exists_uniform_factorial_threshold : valuation_subextension_condition_1) : fixed_space_and_image_decomposition := by
  classical
  intro T m E
  obtain ⟨A, l, fx⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun f : E => f.1
  obtain ⟨G, _, _, _, q, bracket_quadratic_form_le, definable_formula_exists_arrays, -, eva_104⟩ := l.exists_ring_model_of_galois_rat_func ⊤
  have up : ∀ {f}, f ∈ T.exists_base_coordinates_of_galois_stable_line A → f ∈ m.B ⊤ A := fun h => m.sum_smul_div_pow_mem.2 ⟨h, m.is_integral_over_top _⟩
  refine algebraic_adjoin_of_subset (eventual_valuation_forall (P := fun (i : E × m.χ) _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.WittCoordinateLift V x → m.cartier_image_condition k x →
    (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    V.valuation (T.ev x (m.compare_compatible_matrix_images i.2)) = 1 → σ (T.ev x i.1) = T.ev x i.1) fun i => ?_) fun _ V h x k σ a b c d f u =>
      a.2.elim fun e v => h (⟨f, u⟩, ⟨e, v.1⟩) x k σ a b c d v.2
  obtain ⟨N, n, d, a, b, h1, h2⟩ := exists_uniform_factorial_threshold T m A ⟨l.op, l.le, l.isi_100⟩ _ i.2.2
  have mu := pow_mem (m.mem_submonoid_of_conjugate_period_lattice (K := ⊤) ⊤ i.2) N
  obtain ⟨t, t1, t2⟩ := exists_equivariant_tensor_coefficients (G := G) (a := fun j => ⟨_, up (h1 j).1⟩) (b := fun j => ⟨_, up (h1 j).2.1⟩) (μ := ⟨_, m.top_bound_le_subgroup_bound l.le mu⟩)
    (bracket_quadratic_form_le.forall.2 fun g => Subtype.ext (by
      simp only [eva_104, definable_formula_exists_arrays, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, h2 _ g.2, apply_ite Subtype.val, ZeroMemClass.coe_zero]))
    ⟨_, up (fx i.1)⟩
  refine algebraic_adjoin_of_subset (eventual_valuation_and_1 (eventual_valuation_and_1 (eventual_valuation_forall fun j => eval_fixed_of_mem (f := (t j).1) fun g u => congrArg Subtype.val ((eva_104 ⟨g, u⟩ _).symm.trans (t1 ..)))
    (eval_fixed_of_mem (m.mem_of_mem_function_space mu))) (eventual_valuation_forall fun j => eventual_valuation_and_1 (integral_mem_local_ring m (a j)) (integral_mem_local_ring m (b j)))) fun _ V ⟨⟨e1, e2⟩, spe_100⟩ x k σ h r s z v => ?_
  have s' := fun a u (w : IsAlgebraic ℚ a) => s a u (w.tower_top k)
  have v' : V.valuation (T.ev x (m.compare_compatible_matrix_images i.2 ^ N)) = 1 := by rw [map_pow, map_pow, v, one_pow]
  refine sub_eq_zero.1 ((mul_eq_zero.1 (t2 ℂ ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) (σ.toRingHom.comp ((T.ev x : T.R →+* ℂ).comp
    (Subring.subtype _))) (fun j => e1 j x σ s' z) (e2 x σ s' z))).resolve_left (mul_ne_zero (fun e => ?_) fun e => ?_))
  · exact zero_ne_one ((map_zero _).symm.trans ((congrArg V.valuation e).symm.trans v'))
  have := V.valuation.map_sum_lt one_ne_zero fun j (_ : j ∈ Finset.univ) => submatrix_rows_mul_1 V (s _ (eval_mem_of_generators_mem h (spe_100 j).1) (weighted_bounds_of_iterated_estimate r _)) (eval_mem_of_generators_mem h (spe_100 j).2)
  have e' : ∑ j, T.ev x (a j) * T.ev x (b j) = T.ev x (m.compare_compatible_matrix_images i.2 ^ N) := by simpa using congrArg (T.ev x) (h2 1 (one_mem _))
  simp only [sub_mul, Finset.sum_sub_distrib] at this
  rw [show ∑ j, σ (T.ev x (a j)) * T.ev x (b j) = 0 from e, e', zero_sub, Valuation.map_neg, v'] at this
  exact this.false

end finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
