import P.ExistsSubstHomPreservingConstant_M02626
set_option autoImplicit false
set_option pp.maxSteps 25
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.block_matrix_data
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}

theorem valuation_polynomial_transfer (u0 : threshold_subspace_1) (parabolic_conjugation_integrality : exists_adjoint_weight_projector) (integral_field_realization_norm_of_coords : weighted_residue_transform) (sub : parabolic_automorphism_condition) (analytic_polynomial_bound_condition_holds : analytic_polynomial_bound_condition_1) (valuation_intermediate_field_1 : valued_extension_condition_9) (integral_finset_condition : intermediate_field_valuation_condition_2) (new : arithmetic_valuation_condition_2) : differential_height_field_valuation_condition := by
  intro T m V p G s g Φ x I τ A π S₀ exists_integral_commutator_expansion mp x1 dt o le compatible_lift_of_unit_eval pi hS
  obtain ⟨⟨c, bounded_relation_complexity_of_section_coordinate⟩, ⟨pb, fx⟩, fr⟩ := exists_integral_commutator_expansion
  obtain ⟨γ, g1, g2⟩ := recursive_weight_bound parabolic_conjugation_integrality T
  obtain ⟨k, hk, n⟩ := exists_nonvanishing_derivation_evaluation c
  obtain ⟨lt, h_loc_21154, h_loc_14093⟩ := valuation_prime_and_root_lt_one G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have ex : ∀ f, T.ev x (Φ f) = T.ev x f := fun f => by rw [pb, fx]
  have rational_matrix_bound_of_similitude := (valuation_intermediate_field_1 T m V p G x I τ c).1 bounded_relation_complexity_of_section_coordinate
  obtain ⟨S, hs⟩ : ∃ S : Subring ℂ, ∀ a, a ∈ S ↔ a ∈ V ∧ a ∈ Alg_100 := ⟨V.toSubring ⊓ Alg_100.toSubfield.toSubring, fun _ => Iff.rfl⟩
  obtain ⟨l, -, l1, exists_square_decomposition_of_quartic, exi_119⟩ := exists_subst_hom_preserving_constant (S := S) (a := (Fin.cons 0 .X : Fin (T.n + 1) → MvPowerSeries (Fin T.n) ℂ))
    (Fin.cases (map_zero _) constantCoeff_X) (Fin.cases (zero_mem _) variable_mem_coordinate_sublattice)
  obtain ⟨τ', hτ⟩ : ∃ τ' : T.R →ₐ[Alg_100] MvPowerSeries (Fin T.n) ℂ, ∀ f, τ' f = l (τ f) := ⟨l.comp τ, fun _ => rfl⟩
  have t0 : τ' (m.z (I 0)) = 1 := by rw [hτ, c.2.2.2, exi_119, x1, map_one]; exact add_zero _
  have tb : ∀ b : Fin T.n, τ' (m.z (I b.succ)) = C (T.ev x (m.z (I b.succ))) + .X b := fun b => by rw [hτ, c.2.2.2, exi_119]; rfl
  have scaled_matrix_product_expansion : ∀ f, constantCoeff (τ' f) = T.ev x f := fun f => by rw [hτ, l1, c.2.2.1]
  have h_mem_716 : ∀ {f}, CompatibleRingLift V (τ f) → τ' f ∈ coordinate_sublattice_2 S _ := fun {f} h => hτ f ▸ exists_square_decomposition_of_quartic _ (mem_coordinate_sublattice_iff_1.2 fun a => (hs _).2 ⟨h a, rational_matrix_bound_of_similitude f a⟩)
  have t1 : ∀ (b : Fin T.n) f, coeff (.single b 1) (τ' f) = coeff (.single b.succ 1) (τ f) := fun b f => by
    have : coeff (.single b 1) (τ' f) = ∑ b', coeff (.single b' 1) (τ f) * coeff (.single b 1) (τ' (m.z (I b'))) :=
      deriv_eval_eq_sum_linear_coeff_mul_deriv u0 G c (.mk' (fun f => coeff (.single b 1) (τ' f)) fun f g => by simp only [map_add]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, map_mul, coeff_single_one_mul_2, scaled_matrix_product_expansion]) (fun a => by simp only [AddMonoidHom.mk'_apply, map_algebraic_constant_1, coeff_single_one_const]) f
    rw [this, Fin.sum_univ_succ, t0, ← map_one C, coeff_single_one_const]
    simp [tb, coeff_single_one_const, coeff_single_var]
  obtain ⟨h', h1, h2⟩ := exists_inverse_of_constant_coeff_one (h_mem_716 (fr (I 0)).1) (by rw [scaled_matrix_product_expansion, ex, x1])
  have h3 : constantCoeff h' = 1 := by simpa only [map_mul, scaled_matrix_product_expansion, ex, x1, one_mul, map_one] using congrArg constantCoeff h2
  have hψ : ∀ b : Fin T.n, ∃ ψ ∈ coordinate_sublattice_2 S (Fin T.n), MvPowerSeries.X b ^ p + p • ψ =
      τ' (Φ (m.z (I b.succ))) * h' - C (T.ev x (m.z (I b.succ))) := fun b => by
    obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ : ∃ N ∈ coordinate_sublattice_2 S (Fin T.n), p * N = τ' (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) :=
      ⟨l (τ (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) * C (p : ℂ)⁻¹), exists_square_decomposition_of_quartic _ (mem_coordinate_sublattice_iff_1.2 fun a => (hs _).2 (by
        rw [coeff_mul_C, ← div_eq_mul_inv]; exact ⟨mp _ _ a, div_mem (rational_matrix_bound_of_similitude _ a) (natCast_mem _ p)⟩)), by
        rw [hτ, ← map_natCast l, ← map_mul, mul_left_comm, ← map_natCast C, ← map_mul, mul_inv_cancel₀ p0, map_one, mul_one]⟩
    have polynomial_bound_by_sixth_power := congrArg (fun F => (C (constantCoeff F) : MvPowerSeries (Fin T.n) ℂ)) power_growth_estimate_of_le_pow
    simp only [map_mul, map_sub, map_pow, map_natCast, scaled_matrix_product_expansion, ex, x1, map_one] at polynomial_bound_by_sixth_power
    simp only [map_mul, map_sub, map_pow, t0, tb] at power_growth_estimate_of_le_pow
    have a1 : C (T.ev x (m.z (I b.succ))) ∈ coordinate_sublattice_2 S (Fin T.n) := constant_mem_coordinate_sublattice ((hs _).2 ⟨c.1.1 _, bounded_relation_complexity_of_section_coordinate _⟩)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq G.1 (⟨_, a1⟩ : coordinate_sublattice_2 S (Fin T.n)) ⟨_, variable_mem_coordinate_sublattice b⟩
    replace hr : (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p = C (T.ev x (m.z (I b.succ))) ^ p + MvPowerSeries.X b ^ p +
      (p : MvPowerSeries (Fin T.n) ℂ) * C (T.ev x (m.z (I b.succ))) * MvPowerSeries.X b * r.1 := congrArg Subtype.val hr
    refine ⟨_, add_mem (sub_mem (mul_mem n1 h1) (constant_mem_coordinate_sublattice (a := constantCoeff N) (mem_coordinate_sublattice_iff_1.1 n1 0))) (mul_mem (mul_mem a1 (variable_mem_coordinate_sublattice b)) r.2), ?_⟩
    rw [nsmul_eq_mul]
    linear_combination h' * power_growth_estimate_of_le_pow - polynomial_bound_by_sixth_power - (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p * h2 - hr
  choose ψ bracket_quadratic_form_le definable_formula_exists_arrays using hψ
  have eva_104 : ∀ b, constantCoeff (MvPowerSeries.X b ^ p + p • ψ b) = 0 := fun b => by
    simp only [definable_formula_exists_arrays, map_sub, map_mul, scaled_matrix_product_expansion, ex, h3, constantCoeff_C, mul_one, sub_self]
  have definable_exists_finite_coefficient_data : ∀ b d, coeff (.single d 1) (ψ b) = ((p : ℂ)⁻¹ • mollify_support_and_fderiv x I τ Φ) b d := fun b d => by
    have a := congrArg (coeff (.single d 1)) (definable_formula_exists_arrays b)
    have a' := congrArg (coeff (.single d 1)) h2
    rw [map_add, coeff_X_pow, if_neg (fun e => G.1.one_lt.ne (by simpa using congrArg Finsupp.degree e)), map_nsmul, map_sub,
      coeff_single_one_const, coeff_single_one_mul_2, scaled_matrix_product_expansion, ex, h3, t1, nsmul_eq_mul] at a
    rw [coeff_single_one_mul_2, scaled_matrix_product_expansion, ex, x1, h3, t1, ← map_one C, coeff_single_one_const] at a'
    refine (eq_inv_mul_iff_mul_eq₀ p0).2 ?_
    rw [mollify_support_and_fderiv, of_apply]
    linear_combination a + T.ev x (m.z (I b.succ)) * a'
  obtain ⟨ε, e1, e2, spe_100⟩ := new V p T.n π ψ S₀ (coordinate_sublattice_2 S _) G.1 lt pi (fun F => mem_coordinate_sublattice_iff_1.trans ((forall_congr' fun a => hs _).trans forall_and))
    (fun b => ⟨bracket_quadratic_form_le b, by simpa [G.1.ne_zero] using eva_104 b, (hS b).1, (hS b).2.1, by simp only [definable_exists_finite_coefficient_data]; exact (hS b).2.2⟩)
    (by simp only [definable_exists_finite_coefficient_data]; exact dt)
  have extend_rational_matrix_algebra : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, ∃ j : ℕ, p ^ j * f ∈ m.B V A := fun f h => ((integral_field_realization_norm_of_coords T m V p G).2.1 f).1.imp fun j i =>
    Subring.subset_closure ⟨fun a k => by rw [map_mul, map_pow, map_natCast, h a k], i⟩
  obtain ⟨a, ha⟩ : ∃ a : T.R →ₐ[Alg_100] ℂ, ∀ f h, a f = ε ⟨τ' f, h⟩ := by
    obtain ⟨a, ha⟩ := exists_extension_of_scaled_integrality ((coordinate_sublattice_2 S _).comap τ'.toRingHom) (ε.comp (τ'.toRingHom.restrict _ _ fun _ h => h)) (p := p)
      (map_natCast (algebraMap Alg_100 T.R) p ▸ (Nat.cast_ne_zero.2 G.1.ne_zero : (p : Alg_100) ≠ 0).isUnit.map _) p0 fun f =>
        ((integral_field_realization_norm_of_coords T m V p G).2.1 f).1.imp fun j i => i.map_of_comp_eq (Subring.inclusion fun f h => h_mem_716 (compatible_lift_of_unit_eval f (mem_subgroup_space_of_mem_top le h)))
          (RingHom.id _) rfl
    refine ⟨⟨a, fun d => ?_⟩, fun f h => ha ⟨f, h⟩⟩
    obtain ⟨j, hj⟩ := extend_rational_matrix_algebra _ fun a _ => (T.ρ a).commutes d
    have := (ha ⟨_, h_mem_716 (compatible_lift_of_unit_eval _ hj)⟩).trans (e1 _ (p ^ j * d.1) (show τ' (p ^ j * algebraMap Alg_100 T.R d) = _ by
      simp only [map_mul, map_pow, map_natCast, map_algebraic_constant_1]))
    simp only [map_mul, map_pow, map_natCast] at this
    exact mul_left_cancel₀ (pow_ne_zero j p0) this
  obtain ⟨L, h_loc_19327, L1, L2, period_coordinate_list⟩ := exists_subst_hom_preserving_constant eva_104 fun b => add_mem (pow_mem (variable_mem_coordinate_sublattice b) p) (nsmul_mem (bracket_quadratic_form_le b) p)
  have sc : ∀ {B : Type} [CommRing B] [Algebra Alg_100 B] (b : T.R →ₐ[Alg_100] B) (t : B) j u, T.ideal_tuple_condition j u →
      (Polynomial.aevalTower b t).comp γ u = b u * t ^ j := fun b t j u d =>
    (congrArg (Polynomial.aevalTower b t) (g2 j u d)).trans (Polynomial.eval₂_monomial _ _)
  have key : ∀ j u, T.ideal_tuple_condition j u → τ' (Φ u) * h' ^ j = L (τ' u) := fun j u d => by
    refine (sc (τ'.comp Φ.toAlgHom) h' j u d).symm.trans ((sub T m V p G k hk x I τ n c.2.2 _ _ (fun f => ?_) u).trans
      (Eq.trans ?_ (sub T m V p G k hk x I τ n c.2.2 _ (L.comp τ') (fun f => (L1 _).trans (scaled_matrix_product_expansion f)) u).symm))
    · exact (Polynomial.hom_eval₂ (γ f) _ constantCoeff h').trans ((congrArg₂ (fun a b => (γ f).eval₂ a b)
        (RingHom.ext fun f => (scaled_matrix_product_expansion _).trans (ex f)) h3).trans (g1 f x))
    · refine congrArg (subst · (τ u)) (funext fun b => congrArg (· - _) ((sc _ _ 1 _ (m.map_zeta_ratio_inv_action _)).trans ?_))
      show τ' (Φ _) * h' ^ 1 = L (τ' _)
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [t0, map_one, pow_one, h2]
      · rw [tb, period_coordinate_list, definable_formula_exists_arrays, pow_one, add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, t = ε ⟨h', h1⟩ := ⟨_, rfl⟩
  have kronecker_mul_vec_apply_1 : ∀ j, ∀ u ∈ m.B V A, T.ideal_tuple_condition j u → a (Φ u) * t ^ j = T.ev x u := fun j u b d => by
    have mem : τ' (Φ u) ∈ coordinate_sublattice_2 S _ := by
      rw [← mul_one (τ' _), ← one_pow j, ← h2, mul_pow, mul_left_comm, key j u d]
      exact mul_mem (pow_mem (h_mem_716 (fr _).1) j) (L2 _ (h_mem_716 (compatible_lift_of_unit_eval u b)))
    rw [ha _ mem, ht, ← map_pow ε, ← map_mul ε, ← scaled_matrix_product_expansion]
    exact e2 _ ⟨_, h_mem_716 (compatible_lift_of_unit_eval u b)⟩ ((key j u d).trans (h_loc_19327 _))
  have exists_unimodular_congr_lower_bound_of_diag := fun i => kronecker_mul_vec_apply_1 1 _ (mem_subgroup_space_of_mem_top le (projective_filtration_family m V i).2) (m.map_zeta_ratio_inv_action i)
  have h_loc_14697 : t ≠ 0 := fun z => by
    have := (exists_unimodular_congr_lower_bound_of_diag (I 0)).trans x1
    rw [z, pow_one, mul_zero] at this
    exact zero_ne_one this
  have exists_uniform_fixed_space_bounds : t ∈ Alg_100 := by
    have := is_algebraic_of_mul_le_span_pow integral_field_realization_norm_of_coords G ((Polynomial.aevalTower (a.comp Φ.toAlgHom) t).comp γ) (fun i => Set.mem_of_eq_of_mem
      ((sc _ _ 1 _ (m.map_zeta_ratio_inv_action i)).trans (exists_unimodular_congr_lower_bound_of_diag i)) (bounded_relation_complexity_of_section_coordinate i)) (Φ.symm (m.z (I 0)))
    rwa [sc _ _ 1 _ (ideal_tuple_map (s := s⁻¹) (g := g⁻¹) (fun y f => by
      rw [← Φ.apply_symm_apply f, pb, T.adjoint_commutator_estimate, smul_inv_smul, smul_inv_smul, Φ.symm_apply_apply]) (m.map_zeta_ratio_inv_action _)), show a.comp Φ.toAlgHom
        (Φ.symm _) = 1 from (congrArg a (Φ.apply_symm_apply _)).trans ((ha _ (t0 ▸ one_mem _)).trans (e1 _ 1
          (t0.trans (map_one C).symm))), one_mul, pow_one] at this
  have matrix_relation_of_mem : ∀ f, a f ∈ Alg_100 := fun f => Φ.apply_symm_apply f ▸ is_algebraic_of_mul_le_span_pow integral_field_realization_norm_of_coords G (a.comp Φ.toAlgHom) (fun i => Set.mem_of_eq_of_mem
    (eq_div_of_mul_eq (pow_ne_zero 1 h_loc_14697) (exists_unimodular_congr_lower_bound_of_diag i)) (div_mem (bounded_relation_complexity_of_section_coordinate i) (pow_mem exists_uniform_fixed_space_bounds 1))) (Φ.symm f)
  have pairing_bound_of_geometric_decay : ∀ f, CompatibleRingLift V (τ f) → V.valuation ((a f - T.ev x f) / π - ∑ d : Fin T.n, coeff (.single d.succ 1) (τ f) * S₀ d) < 1 :=
    fun f h => by simpa only [← ha, scaled_matrix_product_expansion, t1] using spe_100 ⟨_, h_mem_716 h⟩ (ha f _ ▸ matrix_relation_of_mem f)
  obtain ⟨y, hy⟩ := (analytic_polynomial_bound_condition_holds T m _ ((T.up A o).2.1 _ ((T.up A o).2.2 g⁻¹))).2 a (c.1.2.imp fun d e => ⟨e.1, fun z => by
    have i := compatible_lift_of_unit_eval (m.compare_compatible_matrix_images d) (mem_subgroup_space_of_mem_top le (prod_mem fun i _ => pow_mem (projective_filtration_family m V i).2 _))
    have := weighted_bounds_mul h_loc_14093 (add_mem (smul_mem_subring_matrix (pairing_bound_of_geometric_decay _ i)) (sum_mem fun d (_ : d ∈ Finset.univ) => mul_mem (i (.single d.succ 1)) (hS d).1))
    rw [sub_add_cancel, mul_div_cancel₀ _ h_loc_21154, z, zero_sub, Valuation.map_neg] at this
    exact this.ne e.2⟩)
  have mixed_anticommutator_eq_scaled_delta : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ev y f = a f := fun f h => (hy f fun b k => h b k.1).symm
  have finite_closure_of_mul_sub_mul := fun f => ((integral_finset_condition T m V p G).2 A f).1.1
  refine ⟨y, (m.sep A o le x ((Units.mk0 t h_loc_14697 * s) • g • y) fun f h => ?_).imp fun b e => ⟨e.1, _, e.2⟩,
    fun i => mixed_anticommutator_eq_scaled_delta _ (finite_closure_of_mul_sub_mul _ (mem_subgroup_space_of_mem_top le (projective_filtration_family m V i).2)).1 ▸ matrix_relation_of_mem _, fun f h i => mixed_anticommutator_eq_scaled_delta f h ▸ pairing_bound_of_geometric_decay f i⟩
  obtain ⟨j, hj⟩ := extend_rational_matrix_algebra f h
  obtain ⟨N, u, u1, mem_subfield_of_algebraic_sequence⟩ := ((integral_finset_condition T m V p G).2 A _).2 hj
  have : T.ev ((Units.mk0 t h_loc_14697 * s) • g • y) (p ^ j * f) = T.ev x (p ^ j * f) := by
    rw [mem_subfield_of_algebraic_sequence, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, ← kronecker_mul_vec_apply_1 i _ (u1 i).2 (u1 i).1, mul_comm, hy _ (by
      rintro _ ⟨-, b, k, rfl⟩
      exact fixed_of_conjugate_fixed parabolic_conjugation_integrality pb (by simpa [mul_assoc] using (finite_closure_of_mul_sub_mul _ (u1 i).2).1 b k)), pb]
    exact (u1 i).1 _ _
  simp only [map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero j p0) this

end finite_scale_index.ValuationLinearAlgebra.block_matrix_data
