import P.ValuationComparisonOfConjugation_M97337
import P.ScaledMulMemFiltration_M32929
import P.ExistsRingMapsWithNilpotentImages_M75305

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions.A
open Matrix Complex PadicInt
open multivariate_polynomial_analytic_hypothesis (Pad_200)
variable {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem fixed_of_rational_approximation (v : Pad_200 p) {σ : InvariantTensorStabilizer} (h : ∀ a, v.ν (σ a) = v.ν a) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε) : σ a = a := by
  rw [← sub_eq_zero, ← v.ν.eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (v.ν.nonneg _)
  obtain ⟨q, hq⟩ := ha _ (half_pos e)
  have : σ a - a = σ (a - q) - (a - q) := by simp
  have t := v.ν.sub_le_add (σ (a - q)) (a - q)
  rw [h] at t; rw [this]; linarith
theorem mem_adjoin_iff_exists_preimage (analytic_estimate_of_symplectic_shift : valuation_integrality_condition_4) (u : bounded_lattice_pairs_of_mem p) (h2 : 2 < p) {a : ℂ} (ha : ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, u.v.ν (a - q) < ε) : a ∈ u.j.range :=
  (analytic_estimate_of_symplectic_shift p u a h2).2 ((analytic_estimate_of_symplectic_shift p u a h2).1 fun _ s => fixed_of_rational_approximation u.v s.1 ha) (fixed_of_rational_approximation u.v (fun a => (u.v.fr a).1) ha)
theorem is_algebraic_of_forall_valuation_subrings {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {u : bounded_lattice_pairs_of_mem p} {w : integral_matrix_polynomial_bound.PadicComplexValuation p} (e : TupleClosureAxioms u w) {y : complex_coordinate_condition D.n ℝ} (g : MatrixReduction.Num_100 C u.v y) : integral_matrix_polynomial_bound.admissible_real_coordinates w C y := by
  classical
  obtain ⟨hy, ⟨T, hT, pr⟩, -⟩ := g
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y hy)
  haveI : Nonempty (Fin (C.r 3)) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => u.v.ν (C.θ 3 y i)
  have m : 0 < u.v.ν (C.θ 3 y i) := (u.v.ν.pos h₀).trans_le (hi i₀)
  have nm : multivariate_polynomial_analytic_hypothesis.sum_sq_norm_inner_matrix_mul_vec_eq C u.v y = u.v.ν (C.θ 3 y i) := le_antisymm (ciSup_le hi) (Finite.le_ciSup (fun i => u.v.ν (C.θ 3 y i)) i)
  have le : ∀ j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact (div_le_one m).2 (hi j)
  refine ⟨i, hy, u.v.ν.pos_iff.1 m, fun j => (e _).2 (le j), T, hT, fun j hj => le_antisymm
    ((w.V.valuation_le_one_iff _).2 ((e _).2 (le j))) (not_lt.1 fun h => ?_)⟩
  have one : ∏ j ∈ T, u.v.ν (C.θ 3 y j / C.θ 3 y i) = 1 := by
    simp only [map_div₀, Finset.prod_div_distrib, Finset.prod_const]
    rw [← map_prod, pr, nm, div_self (pow_pos m _).ne']
  rw [← Finset.mul_prod_erase T _ hj] at one
  have a : ∏ j ∈ T.erase j, u.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ a b => ⟨mul_nonneg a.1 b.1, mul_le_one₀ a.2 b.1 b.2⟩) ⟨zero_le_one, le_rfl⟩ fun j _ => ⟨u.v.ν.nonneg _, le j⟩).2
  have b := (weight_lt_of_boundary_bound e).1 h
  nlinarith [u.v.ν.nonneg (C.θ 3 y j / C.θ 3 y i)]
abbrev exists_bounded_eliminant_of_invariant_family (p : ℕ) [Fact p.Prime] : InvariantTensorStabilizer →* ℤ_[p]ˣ := cyclotomicCharacter ℂ p
theorem bounded_eliminant_integrality (σ : InvariantTensorStabilizer) : padic_unit_stabilizer_condition σ (exists_bounded_eliminant_of_invariant_family p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  rw [cyclotomicCharacter.spec p σ ζ h]
  exact congrArg _ (ZMod.val_cast_of_lt (appr_lt _ _))
theorem eliminant_eq_of_fundamental_bounds {σ : InvariantTensorStabilizer} {z : ℤ_[p]ˣ} (h : padic_unit_stabilizer_condition σ z) : z = exists_bounded_eliminant_of_invariant_family p σ := Units.ext (ext_of_toZModPow.1 fun i => by
  have r := isPrimitiveRoot_exp (p ^ i) (pow_ne_zero _ hp.out.ne_zero)
  exact congrArg (Nat.cast : ℕ → ZMod (p ^ i)) (r.pow_inj (appr_lt _ _) (appr_lt _ _)
    ((h i _ r.pow_eq_one).symm.trans (bounded_eliminant_integrality σ i _ r.pow_eq_one))))
def scalar_of_preserves_annihilator (p n : ℕ) [Fact p.Prime] (w : ℤ) (σ : InvariantTensorStabilizer) : transform_compatible n ℤ_[p] := diagonal fun _ => (exists_bounded_eliminant_of_invariant_family p σ ^ w).1
theorem hypersurface_bound_of_jacobian (u : bounded_lattice_pairs_of_mem p) {a : ℂ} (h : IsAlgebraic ℚ a) : u.is_dependent_over_set {a} := fun b hb => by
  rw [Finset.mem_singleton.1 hb]; exact h.tower_top u.K
theorem submodule_limit_empty_scalar (u : bounded_lattice_pairs_of_mem p) (w : ℤ) : u.SubmoduleLimitModel ∅ (scalar_of_preserves_annihilator p n w) := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), by simp [scalar_of_preserves_annihilator], fun σ _ τ _ => by
    simp [scalar_of_preserves_annihilator, diagonal_mul_diagonal, mul_zpow], fun ε e => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p e
  have r := isPrimitiveRoot_exp (p ^ (k + 1)) (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨_, hypersurface_bound_of_jacobian u ((r.isIntegral (pow_pos hp.out.pos _)).tower_top (A := ℚ)).isAlgebraic, fun σ _ f i i' => ?_⟩
  have a : (exists_bounded_eliminant_of_invariant_family p σ).1.appr (k + 1) = 1 := r.pow_inj (appr_lt _ _) (Nat.one_lt_pow k.succ_ne_zero hp.out.one_lt)
    (by rw [← bounded_eliminant_integrality σ _ _ r.pow_eq_one, f _ (Finset.mem_singleton_self _), pow_one])
  have b : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (exists_bounded_eliminant_of_invariant_family p σ) = 1 :=
    Units.ext ((congrArg (Nat.cast : ℕ → ZMod (p ^ (k + 1))) a).trans Nat.cast_one)
  have c₀ : Units.map (toZModPow (k + 1) : ℤ_[p] →+* _).toMonoidHom (exists_bounded_eliminant_of_invariant_family p σ ^ w) = 1 := by rw [map_zpow, b, _root_.one_zpow]
  have c : toZModPow (k + 1) (exists_bounded_eliminant_of_invariant_family p σ ^ w).1 = 1 := by have := congrArg Units.val c₀; exact this
  have d : (exists_bounded_eliminant_of_invariant_family p σ ^ w).1 - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
    rw [← ker_toZModPow, RingHom.mem_ker, map_sub, c, map_one, sub_self]
  have := (norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ) d)
  rw [Matrix.sub_apply, scalar_of_preserves_annihilator, diagonal_apply, one_apply]
  split_ifs
  · exact this.trans_lt hk
  · simpa using e
theorem wt {S : bounded_lattice_pairs_of_mem p → (InvariantTensorStabilizer → transform_compatible n ℤ_[p]) → transform_compatible n ℂ} (s : PadicIntertwinerCompatibility S) (u : bounded_lattice_pairs_of_mem p) {ρ : InvariantTensorStabilizer → transform_compatible n ℤ_[p]} (r : u.SubmoduleLimitModel ∅ ρ) (P : transform_compatible n ℂ) (w : ℤ)
    (m : ∀ i j, P i j ∈ u.j.range) (h : ∀ σ ∈ u.G ∅, P * (matrix_condition_quadratic_update (ρ σ)).map u.j = u.j (exists_bounded_eliminant_of_invariant_family p σ).1.1 ^ w • P) :
    P * S u ρ = (w : ℂ) • P := by
  choose h₀ e using m
  obtain rfl : P = (Matrix.of h₀).map u.j := Matrix.ext fun i j => (e i j).symm
  rw [s.affine_relation_arithmetic_action u ∅ ρ _ _ r (submodule_limit_empty_scalar u w) fun σ g => Matrix.map_injective u.j.injective (by
    show Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, h σ g, matrix_condition_quadratic_update, scalar_of_preserves_annihilator, diagonal_map PadicInt.coe_zero, Matrix.map_mul, diagonal_map (map_zero _),
      smul_eq_diagonal_mul]
    congr 2; funext _
    exact ((map_zpow (Units.map (u.j.comp Coe.ringHom).toMonoidHom) (exists_bounded_eliminant_of_invariant_family p σ) w) ▸ Units.val_zpow_eq_zpow_val
      (Units.map (u.j.comp Coe.ringHom).toMonoidHom (exists_bounded_eliminant_of_invariant_family p σ)) w).symm),
    s.cyc u ∅ _ (fun _ => w) (submodule_limit_empty_scalar u w) fun σ _ z c => by rw [eliminant_eq_of_fundamental_bounds c]; rfl, smul_eq_diagonal_mul]
theorem proj_comp_smul_add {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) : D.exi_101 y * D.exi_101 y = D.exi_101 y ∧ D.exi_101 y * D.pm y = 0 ∧ D.pm y * D.exi_101 y = 0 ∧
    D.pm y * D.pm y = D.pm y ∧ D.pm y - D.exi_101 y = I • D.complex_structure_intertwine y := by
  have c : D.complex_structure_intertwine y ^ 3 = -D.complex_structure_intertwine y := L.ad_cube_eq_neg (connectedComponentIn_subset _ _ h)
  have a : D.complex_structure_intertwine y ^ 2 = -(I • D.complex_structure_intertwine y * I • D.complex_structure_intertwine y) := by simp [pow_two, smul_smul]
  have b : I • D.complex_structure_intertwine y * (I • D.complex_structure_intertwine y * I • D.complex_structure_intertwine y) = I • D.complex_structure_intertwine y := by
    rw [← neg_neg (I • D.complex_structure_intertwine y * I • D.complex_structure_intertwine y), ← a, mul_neg, smul_mul_assoc, ← pow_succ', c, smul_neg, neg_neg]
  rw [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, a]
  generalize I • D.complex_structure_intertwine y = B at b
  refine ⟨?_, ?_, ?_, ?_, by module⟩ <;>
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, b] <;> module
theorem even_theta_relations_of_arithmetic_data (analytic_estimate_of_symplectic_shift : valuation_integrality_condition_4) (tor : H.rational_box_arithmetic_condition) (abs_charpoly_coeff_le : has_prescribed_valuation_exponents.integral_polynomial_condition_9) (good : has_prescribed_valuation_exponents.analytic_number_field_condition_1) (absolute_valuation_bound_1 : exists_padic_intertwiner_of_odd_prime) (exists_adjoin_range_factorization : multivariate_polynomial_valuation_condition_1) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (cyc : approximate_orbit_error_lower_bound) (S : DerivationEmbeddingInvariance)
    (h_arg_2319 : RankedValueSpace.theta_relation_condition S) (con : period_tuple_condition S) : even_theta_valuation_condition_1 S := fun D complexity_select_option y k combine_arithmetic_bounds r tendsto_inv_pow_at_top_zero => by
  obtain ⟨g, c, ζ, z, h_arg_2319⟩ := h_arg_2319 D complexity_select_option
  obtain ⟨c', ζ', z', con⟩ := con D complexity_select_option
  obtain ⟨c'', -, cyc⟩ := cyc D (S.C D) g complexity_select_option
  have le : D.subobject_of_weighted_submodule D.y₀ ≤ g.𝔱 := sInf_le g.exi_138.1.2
  have cm : D.complex_matrix_function_condition D.y₀ := ⟨g.exi_138.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.exi_138.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K, -, complex_function_space, -, hK, -⟩ := tor D _ cm
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, is_compatible_lie_extension, g_of_lefschetz_and_symmetric_operators⟩ := (good D (S.C D)).1 k y combine_arithmetic_bounds
  haveI := combine_arithmetic_bounds.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := abs_charpoly_coeff_le (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have exi_138 : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have prime_ideal_matrix_lift : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have exists_square_decomposition_of_quartic : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have exi_119 : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := h_arg_2319 p v (by omega) one.1 (fx _ (prime_ideal_matrix_lift _ (.inl rfl)))
  obtain ⟨u, unflatten_column, submodule_rank_bound⟩ := exists_adjoin_range_factorization.1 p e.toLoc
  have exists_uniform_valuation_bound_of_is_algebraic : TupleClosureAxioms u e.w := fun x => by rw [unflatten_column]; exact e.valuation_le_pow_of_mem_pow x
  have weierstrass_invariants_and_torsion_mem : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    mem_adjoin_iff_exists_preimage analytic_estimate_of_symplectic_shift u (by omega) (by rw [unflatten_column]; exact one.2 a ha)
  have map_affine_points : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := weierstrass_invariants_and_torsion_mem a ha; exact (u.hj b).1
  obtain ⟨matrix_transform_bound, matrix_transform_bound_mono_1⟩ := absolute_valuation_bound_1 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (eventually_analytic_orbit_relation D (S.C D) p matrix_transform_bound matrix_transform_bound_mono_1).1 u y ⟨combine_arithmetic_bounds.1, map_affine_points _ (l1 combine_arithmetic_bounds.2.2.1), fun i j => map_affine_points _ (l1 (combine_arithmetic_bounds.2.2.2 i j))⟩
  obtain ⟨measure_parameter, t₀, -⟩ := (eventually_analytic_orbit_relation D (S.C D) p matrix_transform_bound matrix_transform_bound_mono_1).1 u _ ⟨h₀.1, map_affine_points _ (exists_square_decomposition_of_quartic h₀.2.2.1), fun i j => map_affine_points _ (exists_square_decomposition_of_quartic (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ := cyc p e eg (by omega)
  have e₀ : measure_parameter = (-ε) • I • block_mem_lie_algebra_iff D.y₀ := by
    obtain ⟨-, ρ, mk, exists_finite_level_representatives, a⟩ := t₀
    obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := proj_comp_smul_add h₀.1
    have f := fun σ h => cyc u unflatten_column submodule_rank_bound σ h _ _ (bounded_eliminant_integrality σ) (mk σ h)
    have m1 := fun i j => weierstrass_invariants_and_torsion_mem _ (exi_119 (hK i j).1)
    have dot_product_singleton_words := fun i j => weierstrass_invariants_and_torsion_mem _ (exi_119 (hK i j).2)
    have tez_100 := wt matrix_transform_bound_mono_1 u exists_finite_level_representatives _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have twm_100 := wt matrix_transform_bound_mono_1 u exists_finite_level_representatives _ (-ε) dot_product_singleton_words fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, mul_one]; module
    have analytic_tensor_entry := wt matrix_transform_bound_mono_1 u exists_finite_level_representatives (1 - D.exi_101 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (dot_product_singleton_words i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, mul_one, one_mul, zpow_zero]; module
    apply L.ad_injective_1 (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.ad_smul_of_comm_ring, L.ad_smul_of_comm_ring]
    rw [sub_mul, sub_mul, one_mul, tez_100, twm_100] at analytic_tensor_entry
    show _ = _ • I • D.complex_structure_intertwine D.y₀
    rw [← closed_pair_orbit_bound]; push_cast at analytic_tensor_entry ⊢
    linear_combination (norm := module) analytic_tensor_entry
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.weighted_monomial_mem.symplectic_phase_eq.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w matrix_transform_bound Q _ y measure_parameter θ (by omega) (by rw [unflatten_column]; exact one.1) (weierstrass_invariants_and_torsion_mem _ (prime_ideal_matrix_lift _ (.inr rfl))) exists_uniform_valuation_bound_of_is_algebraic matrix_transform_bound_mono_1 q ⟨i, ch⟩
      (is_algebraic_of_forall_valuation_subrings exists_uniform_valuation_bound_of_is_algebraic (by rw [unflatten_column]; exact g_of_lefschetz_and_symmetric_operators p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, exists_finite_level_representatives, a⟩ := t
    obtain ⟨x, x1, deformed_anticommutator⟩ := RankedValueSpace.exists_automorphism_determining_element k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact matrix_transform_bound_mono_1.loc u {x} ρ Q ⟨hypersurface_bound_of_jacobian u x1, exists_finite_level_representatives.2.1, fun σ h τ h' => exists_finite_level_representatives.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, evr_100, blm_100⟩ := exists_finite_level_representatives.2.2.2 η h; ⟨b, evr_100, fun σ h => blm_100 σ (s h)⟩⟩
      fun σ h => v σ _ (deformed_anticommutator σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end finite_scale_index.IntegralExtensions.A
