import P.ExistsCommonNumberField_M49325
import P.ExistsSiegelCombinationMatrix_M60285
import P.MemPeriodLatticeIff_M06372

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open ComplexArithmetic.K.AdjointGeneratingTriple in
private theorem normalized_point_smul {N : ℕ} (h : Adj_101 Ω) (h' : Adj_101 Ω') (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : theta_coefficient M Ω = κ • theta_coefficient M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    exi_109 N Ω (torsion_card_le_degree_pow M l) = κ • exi_109 N Ω' (torsion_card_le_degree_pow M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : ComplexArithmetic.K.exi_110 M W 0 = theta_coefficient M W :=
    funext fun b => by simp [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, sym, ex_zero_2, theta_coefficient]
  have key := (h.aut_100 h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, field_range_le_of_ratios_generate b = (M : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier u := ⟨(j : ℤ) • up b, by
    rw [integral_generator_mod_prime, period_pair_smul_1, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : torsion_card_le_degree_pow M l + field_range_le_of_ratios_generate b = (M : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier (l + u) := by rw [torsion_card_le_degree_pow, hu, ← smul_add, ← weierstrass_p_add]
  rw [Pi.smul_apply, generic_point_eq_orbit_eval h, generic_point_eq_orbit_eval h', trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem adjoint_orbit_denominator_bound {N n : ℕ} (h : Adj_101 Ω) (hN : Even N) (M₀ : M ≠ 0) (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (exi_109 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (exi_109 N Ω (torsion_card_le_degree_pow M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := arithmetic_height_condition_holds g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem weierstrass_relation_of_vanishing (h : Adj_101 Ω) {n : ℕ} {Q : MvPolynomial (FiniteRelationWitnesses (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (exi_109 2 Ω a) Q = 0) (w : Fin g → ℂ) : eval (weierstrass_root_parameters 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := weierstrass_root_parameters_double h a
  simpa [hc, eval_smul_of_homogeneous_ternary hQ, c₀] using k ((2 : ℝ) • a)

theorem exists_period_preserving_linear_equiv {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0) (hM : differential_dimension_bound g ∣ M)
    (h : Adj_101 Ω') {κ : ℂ} (k : theta_coefficient M z.Ω = κ • theta_coefficient M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ period_subgroup_locus Ω' ↔ v ∈ period_subgroup_locus z.Ω) ∧
      ∀ w, ∃ a : ℂ, weierstrass_root_parameters 2 z.Ω w = a • weierstrass_root_parameters 2 Ω' (T w) := by
  have h_mem_2487 := z.exi_130
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * genus_level_degree_bound g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have sta_101 := normalized_point_smul h_mem_2487 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have infinite_place_bounds_1 : κ ≠ 0 := fun q => normalized_point_ne_zero h_mem_2487 even_two two_ne_zero _ (by rw [sta_101 0, q, zero_smul])
  have mat_110 (l) : ∃ a, (2 : ℝ) • a = torsion_card_le_degree_pow M l ∧ ∃ c : ℂ, weierstrass_root_parameters 2 z.Ω (eve_101 z.Ω a) = c • weierstrass_root_parameters 2 Ω' (eve_101 Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := weierstrass_root_parameters_double h_mem_2487 ((2 : ℝ)⁻¹ • torsion_card_le_degree_pow M l)
    obtain ⟨c', -, hc'⟩ := weierstrass_root_parameters_double h ((2 : ℝ)⁻¹ • torsion_card_le_degree_pow M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by simp [q, torsion_card_le_degree_pow, AdjointGeneratingTriple.lattice_embedding_zero]⟩
    rw [mul_smul, mul_smul, ← hc', ← sta_101, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ := arithmetic_system_of_density mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds g 2 M L z even_two
    (matrix_condition_at_two g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : FiniteRelationWitnesses (Fin g) 2) : MvPolynomial (FiniteRelationWitnesses (Fin g) 2) ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := adjoint_orbit_denominator_bound (n := d - 1) h_mem_2487 even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := mat_110 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := mat_110 0
  have mab_100 := (torus_embedding_of_approximation h_mem_2487).projective_embedding_coordinate_comparison (torus_embedding_of_approximation h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, weierstrass_relation_of_vanishing h_mem_2487 (hom b) (hρ b hb).1, weierstrass_relation_of_vanishing h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := plane_point_data.normalized_point_product_formula arithmetic_height_condition_holds h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o => o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (torsion_card_le_degree_pow M l)
          rw [sta_101, eval_smul_of_homogeneous_ternary (hom b), mul_eq_zero_iff_left (pow_ne_zero _ infinite_place_bounds_1)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := weierstrass_root_parameters_double h_mem_2487 a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, eval_smul_of_homogeneous_ternary (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (torus_embedding_of_approximation h_mem_2487).bounded_numerator_lift (torus_embedding_of_approximation h)
    ((torus_embedding_of_approximation h_mem_2487).polynomial_relations_of_system_labels (torus_embedding_of_approximation h) mab_100) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : eve_101 W 0 = 0 := by
        funext i
        simp [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem exists_scalar_reduction {L : Type} [Field L] [NumberField L] (z : AlgebraicPeriodData g M L) (M₀ : M ≠ 0) (hM : differential_dimension_bound g ∣ M)
    (h : Adj_101 Ω') {κ : ℂ} (k : theta_coefficient M z.Ω = κ • theta_coefficient M Ω') : lattice_relation (period_subgroup_locus z.Ω) (period_subgroup_locus Ω') :=
  (exists_period_preserving_linear_equiv z M₀ hM h k).imp fun _ hT => hT.1

end NumberFieldEmbeddings_1
