import P.IntegralMatrixHypotheses_M67818
import P.DifferentialHeightData_M07810
import P.SiegelZilberPinkHeightBound_M91952
import P.HeightBoundReduction_M84747

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (SurjectiveParabolicLieEndomorphism)
open Lie (ProductFieldAutomorphism)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends ad_rat_cast mul_comm_of_special_dimension)
open IsUltrametricDist
variable {n : ℕ} {L : IntegralLieBracket n}

theorem mab_100 (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : local_number_field_condition_2) (hk : (scaled_mul_mem_filtration L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : transform_compatible n F} (a : ProductFieldAutomorphism L g) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using tendsto_inv_pow_at_top_zero
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b evr_100 blm_100 => by
    obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 evr_100)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div blm_100.orderOf_pos.ne' exists_square_decomposition_of_quartic] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := wei_130 n L F hk g a
  refine mul_mem (exists_embedding_transcendental_image homogeneous_triple_comparison hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (exp_ad_mem_of_nilpotent e1)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, intertwines_pow_1 ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at mul_106
  generalize ad L F e ^ k *ᵥ v = w at shifted_commutator_sandwich_eq_zero mul_106 c'
  have t := intertwine_exp (A := (0 : transform_compatible 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, mul_106, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 shifted_commutator_sandwich_eq_zero
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) tendsto_inv_pow_at_top_zero)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩

theorem exists_idempotent_decomposition {D : IsHypersurfacePresentation} (not_countable_image_ball : E.UnitRatioConditions D) {α : transform_compatible D.n ℚ} {h_loc_230 : transform_compatible D.n ℂ} (k : ∀ x, ∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ h_loc_230 *ᵥ x = 0)
    (h : h_loc_230 ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ ∧ h_loc_230 * h_loc_230 = h_loc_230 ∧ ∃ u ∈ U D.L ℂ, (1 - h_loc_230) * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = (1 - h_loc_230) * u) : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α ∈ U D.L ℂ := by
  obtain ⟨η, m, exi_136⟩ := (InvImage.wf (fun η : transform_compatible D.n ℂ => LinearMap.range η.mulVecLin) wellFounded_lt).has_min
    {η | η ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ ∧ η * η = η ∧ ∃ u ∈ U D.L ℂ, (1 - η) * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = (1 - η) * u} ⟨h_loc_230, h⟩
  obtain ⟨c, i, u, u1, mem_subfield_of_algebraic_sequence⟩ := m
  have le : ∀ η', (η' ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ ∧ η' * η' = η' ∧ ∃ u ∈ U D.L ℂ, (1 - η') * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = (1 - η') * u) → η' * η = η := by
    rintro η' ⟨c', i', v, v1, v2⟩
    have cm := mul_comm_of_special_dimension D.mem c c'
    obtain ⟨u', a1, a2, a3⟩ := exists_partial_action (sub_mem (one_mem _) c) (by rw [sub_mul, one_mul, mul_sub, mul_one, i, sub_self, sub_zero]) u1
    obtain ⟨v', evr_100, blm_100, def_100⟩ := exists_partial_action c i v1
    rw [sub_sub_cancel] at a3
    have e := (LinearMap.range_comp_le_range η'.mulVecLin η.mulVecLin).eq_of_not_lt (mulVecLin_mul η η' ▸ exi_136 (η * η')
      ⟨mul_mem c c', by rw [mul_assoc, ← mul_assoc η', ← cm, mul_assoc, i', ← mul_assoc, i], _, mul_mem a1 evr_100, by
        have t := central_matrix_commutes (sub_mem (one_mem _) c) u1
        linear_combination (norm := noncomm_ring) mem_subfield_of_algebraic_sequence - a2 * v' - t * v' - u * def_100 + t + η * v2 - (1 - η') * a3 * v' - (1 - η') * blm_100
          + cm * (u' * v' - v)⟩)
    refine ext_iff_mulVec.2 fun x => ?_
    obtain ⟨y, hy⟩ := e.ge ⟨x, rfl⟩
    rw [← mulVec_mulVec, show η *ᵥ x = η *ᵥ η' *ᵥ y from hy.symm, mulVec_mulVec _ η, cm, mulVec_mulVec, ← mul_assoc, i']
  have exists_alg_equiv_of_fixed_values : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix η ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ ∧ σ.mapMatrix η * η = η := fun σ => by
    have c' : σ.mapMatrix η ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ := chain_matrix_conditions_iff_descends.2 fun x => by
      rw [show ad D.L ℂ x = σ.mapMatrix (ad D.L ℂ (σ.symm ∘ x)) from ((map_matrix_ad σ.toRingHom _).trans (congrArg _
        (funext fun i => σ.apply_symm_apply _))).symm, ← map_mul, ← map_mul, chain_matrix_conditions_iff_descends.1 c]
    refine ⟨c', le _ ⟨c', by rw [← map_mul, i], σ.mapMatrix u, map_mem_unipotent σ.toRingHom u1, ?_⟩⟩
    rw [← map_one σ.mapMatrix, ← map_sub, ← map_mul, ← mem_subfield_of_algebraic_sequence, map_mul]
    exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
  choose a ha using fun j i => analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation (SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1) (c := η i j) fun σ => by
    have := congrArg σ.mapMatrix (exists_alg_equiv_of_fixed_values σ.symm).2
    rw [map_mul, ← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply, mul_comm_of_special_dimension D.mem c (exists_alg_equiv_of_fixed_values σ).1, (exists_alg_equiv_of_fixed_values σ).2] at this
    exact (congrFun₂ this i j).symm
  have z : η = 0 := Matrix.ext fun i j => by
    have e : η *ᵥ Pi.single j 1 = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (a j)) := funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, ha]
    rw [← ha, not_countable_image_ball (a j) fun y m => funext fun i => Complex.ofReal_eq_zero.1 (by
      have := k (η *ᵥ Pi.single j 1) y m
      rw [mulVec_mulVec _ h_loc_230, le _ h, e, IsHypersurfacePresentation.complex_structure_intertwine, finite_scale_index.L.ad_complexification, ← finite_scale_index.L.complexify_mul_vec_1] at this
      exact congrFun this i)]
    exact Rat.cast_zero
  rw [z, sub_zero, one_mul, one_mul] at mem_subfield_of_algebraic_sequence
  exact mem_subfield_of_algebraic_sequence ▸ u1

theorem norm_lt_one_of_trace_bounds : prime_polynomial_of_even_theta := fun rel aut n l H σ => by
  obtain ⟨c, -, rel⟩ := rel n l H σ
  obtain ⟨c', -, aut⟩ := aut n l H σ
  have ok : ∀ c, growth_subalgebra.AffineRelationSystem c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := rel ⊤ ℂ ⊤ (ok c)
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  let A : Subgroup (transform_compatible n ℂ)ˣ := ⟨⟨⟨{g | SurjectiveParabolicLieEndomorphism H.L g.1}, SurjectiveParabolicLieEndomorphism.mul⟩, growth_subalgebra.assemble_one_eq_one⟩, fun {g} h => SurjectiveParabolicLieEndomorphism.exi_104 h g.mul_inv⟩
  let φ : A →* transform_compatible n ℂ := (Units.coeHom _).comp A.subtype
  have weighted_polynomial_degree : Function.Injective φ := Units.val_injective.comp Subtype.val_injective
  have affine_lie_morphism_of_torsion_fixed : ∀ g, ProductFieldAutomorphism H.L g → ∃ a, φ a = g := fun g h => ⟨⟨h.1.unit, h.2⟩, rfl⟩
  have exists_uniform_adjoint_residual_bound : ∀ a, (φ a)⁻¹ = φ a⁻¹ := fun a => (coe_units_inv a.1).symm
  let B : Subgroup A := ⟨(growth_subalgebra.G H ⊤ ⊤).comap φ, fun {a} h => let ⟨_, m, e⟩ := (r2 _ h).2.2
    show φ a⁻¹ ∈ growth_subalgebra.G H ⊤ ⊤ by rw [← exists_uniform_adjoint_residual_bound, inv_eq_right_inv e]; exact m⟩
  choose δ d1 k shifted_commutator_sandwich_eq_zero mul_106 using fun a : A => ((aut ℂ (ok c') (φ a)).1 ⟨a.1.isUnit, a.2⟩).exists
  rw [r1] at shifted_commutator_sandwich_eq_zero
  haveI : Finite (A ⧸ B) := .of_injective (fun x => (⟨δ x.out, d1 _⟩ : 𝒟)) fun x y e => by
    rw [← x.out_eq', ← y.out_eq']
    obtain ⟨k', m, i⟩ := (r2 _ (shifted_commutator_sandwich_eq_zero x.out)).2.2
    suffices z : φ (x.out⁻¹ * y.out) = k' * k y.out from QuotientGroup.eq.2 (show φ _ ∈ growth_subalgebra.G H ⊤ ⊤ by
      rw [z]; exact mul_mem m (shifted_commutator_sandwich_eq_zero y.out))
    refine x.out.1.isUnit.mul_left_cancel (smul_right_injective _ (Nat.cast_ne_zero.2 c'.factorial_ne_zero : (_ : ℂ) ≠ 0) ?_)
    show _ • (φ _ * _) = _ • (φ _ * _)
    rw [← map_mul, mul_inv_cancel_left, ← smul_mul_assoc, mul_106, mul_106, mul_assoc, ← mul_assoc (k _), i, one_mul,
      show δ x.out = δ y.out from congrArg Subtype.val e]
  haveI : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have is_compatible_lie_extension : B.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ h ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), h ^ B.normalCore.index ∈ B.normalCore.toSubmonoid.map φ := fun h m =>
    let ⟨a, e⟩ := affine_lie_morphism_of_torsion_fixed h (r2 h m).1; ⟨_, B.normalCore.pow_index_mem a, e ▸ map_pow φ a _⟩
  have le : growth_subalgebra.G H ⊤ (⊤ : Subring ℂ) ≤ B.normalCore.toSubmonoid.map φ := by
    generalize B.normalCore.index = N at is_compatible_lie_extension exists_uniform_valuation_bound_of_is_algebraic
    refine sup_le (Submonoid.closure_le.2 ?_) (Submonoid.closure_le.2 ?_)
    · rintro _ ⟨ν, z, -, -, rfl⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (Nat.pos_of_ne_zero is_compatible_lie_extension)
      obtain ⟨r, rfl⟩ : IsUnit r := (ne_zero_pow is_compatible_lie_extension (hr.trans_ne z.ne_zero)).isUnit
      obtain rfl : r ^ N = z := Units.ext hr
      exact Set.mem_of_eq_of_mem (map_pow (⟨⟨H.exists_uniform_valuation_bound_of_is_algebraic ν, growth_subalgebra.endomorphism_product_single ν⟩, fun a b => (growth_subalgebra.mul_le_pow_add ν a b).symm⟩ : ℂˣ →* _) r N)
        (exists_uniform_valuation_bound_of_is_algebraic _ (Submonoid.mem_sup_left (Submonoid.subset_closure ⟨ν, r, trivial, trivial, rfl⟩)))
    · rintro _ ⟨i, o, -, a, -, rfl⟩
      have e : ∀ (b : ℂ) (k : ℕ), growth_subalgebra.x H i (k * b) = growth_subalgebra.x H i b ^ k := fun b k => by
        induction k with
        | zero => rw [Nat.cast_zero, zero_mul, growth_subalgebra.root_element_zero, pow_zero]
        | succ k ih => rw [pow_succ, ← ih, (add_le_mul_add_div i o).1, Nat.cast_succ, add_one_mul]
      rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 is_compatible_lie_extension), e]
      exact exists_uniform_valuation_bound_of_is_algebraic _ (Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, o, trivial, _, trivial, rfl⟩))
  haveI nb : B.Normal := ⟨fun a m g => let ⟨_, m', e⟩ := le m; weighted_polynomial_degree e ▸ m' g⟩
  refine ⟨B.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g h => ?_, Function.extend φ
    (fun a => Finite.equivFin (A ⧸ B) a) fun _ => Finite.equivFin (A ⧸ B) 1, fun g g' h h' e => ?_⟩
  · obtain ⟨a, rfl⟩ := affine_lie_morphism_of_torsion_fixed g h
    refine ⟨map_pow φ a _ ▸ B.pow_index_mem a, fun k m => ?_⟩
    obtain ⟨b, rfl⟩ := affine_lie_morphism_of_torsion_fixed k (r2 k m).1
    rw [exists_uniform_adjoint_residual_bound, ← map_mul, ← map_mul]
    exact nb.conj_mem b m a
  · obtain ⟨a, rfl⟩ := affine_lie_morphism_of_torsion_fixed g h
    obtain ⟨b, rfl⟩ := affine_lie_morphism_of_torsion_fixed g' h'
    replace e := (weighted_polynomial_degree.extend_apply _ _ a).symm.trans (e.trans (weighted_polynomial_degree.extend_apply _ _ b))
    rw [exists_uniform_adjoint_residual_bound, ← map_mul]
    exact nb.mem_comm (QuotientGroup.eq.1 (Equiv.injective _ e).symm)

theorem factor_pos_and_le (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) {l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : growth_subalgebra.Std H) : U H.L ℂ ≤ growth_subalgebra.G H ⊤ ⊤ := fun _ =>
  unipotent_subgroup_induction (P := (· ∈ growth_subalgebra.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, is_compatible_lie_extension, h, -⟩ := norm_lt_one_of_trace_bounds n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [finite_scale_index.L.ad_smul_of_comm_ring]; exact a.smul _
    have := (h _ (exp_ad_automorphism_of_nilpotent b)).1
    rwa [← exp_nsmul_nilpotent b, finite_scale_index.L.ad_smul_of_comm_ring, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')] at this)
    fun _ _ _ _ => mul_mem

end finite_scale_index.RankedValueSpace.B
