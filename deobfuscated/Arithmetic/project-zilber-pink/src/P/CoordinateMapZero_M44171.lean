import P.ExistsBoundedEliminantOfInvariantFamil_M03222
import P.ExistsPosOfLocalEvalBounds_M37821
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions.G
open Matrix Complex Polynomial Finset finite_scale_index.L finite_scale_index.has_prescribed_valuation_exponents
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv)
open RankedValueSpace (root_coordinate_condition_2 root_datum_compatible)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)
open Top (BoundedLieFiltration)

def theta_field_condition_3 (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → ∀ 𝔱 x, root_coordinate_condition_2 D 𝔱 x → ∃ (k : BoundedLieFiltration) (N : ℕ), FiniteDimensional ℚ k ∧ 0 < N ∧
  ∀ (p : ℕ) [Fact p.Prime] (u : bounded_lattice_pairs_of_mem p), ¬ p ∣ N → One u.v k → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : transform_compatible D.n ℤ_[p]), padic_unit_stabilizer_condition σ z →
    CompatibleLevelCorrespondences (S.C D) σ x x a → (matrix_condition_quadratic_update a).map u.j = 1 + ((u.j z.1.1)⁻¹ - 1) • D.exi_101 x + (u.j z.1.1 - 1) • D.pm x

variable {n : ℕ} {δ : transform_compatible n ℚ} {b : ℂ} {z : complex_coordinate_condition n ℂ}
theorem complexify_aeval (P : ℚ[X]) : intermediate_field_of_polynomial_hypotheses (aeval δ P) = aeval (intermediate_field_of_polynomial_hypotheses δ) (P.map (algebraMap ℚ ℂ)) :=
  ((aeval_map_algebraMap ℂ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)).symm
theorem ev (h : intermediate_field_of_polynomial_hypotheses δ *ᵥ z = b • z) (P : ℚ[X]) : intermediate_field_of_polynomial_hypotheses (aeval δ P) *ᵥ z = aeval b P • z := by rw [complexify_aeval, aeval_mul_vec_of_mul_vec_eq_smul_1 h, eval_map_algebraMap]
theorem coordinate_map_zero_2 : intermediate_field_of_polynomial_hypotheses (0 : transform_compatible n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem eigenvalue_iff_exists_eigenvector : b ∈ definable_coordinate_bounds δ ↔ ∃ z ≠ 0, intermediate_field_of_polynomial_hypotheses δ *ᵥ z = b • z := ⟨fun h => by
  obtain ⟨z, z0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly (intermediate_field_of_polynomial_hypotheses δ) b).symm.trans
    ((congrArg (Polynomial.eval b) (charpoly_map δ (algebraMap ℚ ℂ))).trans ((eval_map_algebraMap _ b).trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_charpoly δ) (mem_rootSet.1 h).2))))
  exact ⟨z, z0, by rw [sub_mulVec, sub_eq_zero] at e; rw [← e]; exact _root_.funext fun i => by simp [mulVec_diagonal]⟩,
  fun ⟨z, z0, e⟩ => mem_rootSet.2 ⟨minpoly.ne_zero_of_finite ℚ δ, (smul_eq_zero.1 ((ev e _).symm.trans (by
    rw [minpoly.aeval, coordinate_map_zero_2, zero_mulVec]))).resolve_right z0⟩⟩
theorem valuation_mul_vec_le {p : ℕ} {v : Pad_200 p} {A : transform_compatible n ℂ} {r s : ℝ} (h : ∀ i j, v.ν (A i j) ≤ r) (k : ∀ i, v.ν (z i) ≤ s) (i : Fin n) :
    v.ν ((A *ᵥ z) i) ≤ r * s :=
  have tendsto_inv_pow_at_top_zero := (v.ν.nonneg _).trans (h i i)
  sum_induction (s := univ) _ (fun x => v.ν x ≤ r * s) (fun _ _ a b => (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le a b))
    (v.ν.map_zero.trans_le (mul_nonneg tendsto_inv_pow_at_top_zero ((v.ν.nonneg _).trans (k i)))) fun c _ =>
      (map_mul _ _ _).trans_le (mul_le_mul (h i c) (k c) (v.ν.nonneg _) tendsto_inv_pow_at_top_zero)

theorem prime_condition_of_theta_order (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (sep : integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : field_extension_polynomial_condition) (fin : complex_family_condition) (good : analytic_number_field_condition_1) (S : DerivationEmbeddingInvariance) (ord : even_theta_compatibility S) : theta_field_condition_3 S :=
    fun D complexity_select_option 𝔱 x mt => by
  obtain ⟨k₁, _, ord⟩ := ord D complexity_select_option
  obtain ⟨δ, sp, cont_diff_and_polynomial_of_linear_generators, P, hP⟩ := sep D 𝔱 x mt
  obtain ⟨N, is_compatible_lie_extension, ord⟩ := ord 𝔱 x δ mt sp
  have le : D.subobject_of_weighted_submodule x ≤ 𝔱 := sInf_le mt.1.2
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 x ⟨mt.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (mt.2 b).1 (le hb) a (le ha))⟩
  have := h₀.2.1
  have := (finite_coordinate_estimates δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := definable_coordinate_bounds δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨k, _, combine_arithmetic_bounds, l⟩ : ∃ k : BoundedLieFiltration, FiniteDimensional ℚ k ∧ (S.C D).GeneratedFunctionAlgebra k x ∧ k₁ ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ) ≤ k :=
    ⟨k₀ ⊔ _, inferInstance, ⟨h₀.1, inferInstance, le_sup_left (a := k₀) h₀.2.2.1, fun i j => le_sup_left (a := k₀) (h₀.2.2.2 i j)⟩,
      le_sup_right⟩
  choose! u mk using (integral_base_of_positive_level D _ k x combine_arithmetic_bounds).2.1
  have nm : ∀ ψ, root_datum_compatible D 𝔱 ψ → ∀ b ∈ definable_coordinate_bounds ψ, ‖b‖ = 1 := fun ψ h => (weighted_projectors_mul_inverse D x mt.1.1 ψ h.1.1 h.2.1 (mul_vec_mem_of_generators (W := LinearMap.eqLocus
    (exists_positive_trace_ratio ψ).mulVecLin LinearMap.id).2 (fun a m => (lifted_matrix_mul_vec ψ a).trans (congrArg cartier_operator_of_perfect_field (h.2.2 a m))) mt.1.2.2)).2.2.1
  have eA : ∀ {z b}, intermediate_field_of_polynomial_hypotheses δ *ᵥ z = b • z → D.complex_structure_intertwine x *ᵥ z = P.eval b • z := fun h => hP ▸ aeval_mul_vec_of_mul_vec_eq_smul_1 h P
  have : ∀ b, ∃ w : ℤ, (w = 0 ∨ w = 1 ∨ w = -1) ∧ (b ∈ definable_coordinate_bounds δ → P.eval b = -I * w) := fun b => by
    by_cases m : b ∈ definable_coordinate_bounds δ; swap
    · exact ⟨0, .inl rfl, fun x => (m x).elim⟩
    obtain ⟨z, z0, e⟩ := eigenvalue_iff_exists_eigenvector.1 m
    have c := congrArg (· *ᵥ z) (show D.complex_structure_intertwine x ^ 3 = -D.complex_structure_intertwine x from ad_cube_eq_neg (local_approximation_bound.mem_homogeneous_system mt.1.1))
    simp only [pow_three, ← mulVec_mulVec, eA e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at c
    replace c := smul_left_injective ℂ z0 c
    rcases mul_eq_zero.1 (show P.eval b * ((P.eval b + I) * (P.eval b - I)) = 0 by
      linear_combination c - P.eval b * I_mul_I) with h | h
    · exact ⟨0, .inl rfl, fun _ => by simp [h]⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, .inr (.inl rfl), fun _ => by simp [eq_neg_of_add_eq_zero_left h]⟩
    · exact ⟨-1, .inr (.inr rfl), fun _ => by simp [sub_eq_zero.1 h]⟩
  choose wt analytic_tensor_entry hw using this
  have cg := fun M m => (fin D _ k x combine_arithmetic_bounds M m).1
  have mu : ∀ M, 0 < M → ∀ σ σ', bou_100 k σ → bou_100 k σ' → ConjugatePeriodLattice M (u (σ * σ') M) (u σ M * u σ' M) := fun M m σ σ' h h' =>
    cg M m _ _ _ (mk _ ((projection_sum_smul_eq_self k).mul_mem h h')) ((S.C D).mul _ _ _ _ _ _ _ (mk _ h') (mk _ h))
  obtain ⟨N', exists_symplectic_action_with_shift, H⟩ := bounded_parameters_congruent (δ := δ) (wt := wt) (k := k) (u := u) is_compatible_lie_extension (fun b m => ⟨l (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m, by
      obtain ⟨z, z0, e⟩ := eigenvalue_iff_exists_eigenvector.1 m
      have st : ∀ (A : transform_compatible D.n ℝ) (c : ℂ), A.map ofReal *ᵥ z = c • z → A.map ofReal *ᵥ star z = star c • star z := fun A c h => by
        rw [← star_smul, ← h]; exact _root_.funext fun i => by simp [mulVec, dotProduct]
      have e1 := (eA (st (exists_positive_trace_ratio δ) b e)).symm.trans ((congrArg (· *ᵥ star z) (ad_complexification x)).trans (st _ _ ((congrArg (· *ᵥ z) (ad_complexification x)).symm.trans (eA e))))
      replace e1 := smul_left_injective ℂ (star_ne_zero.2 z0) e1
      rw [show star b = b⁻¹ from (Complex.inv_eq_conj (nm δ sp.1 b m)).symm, hw b m, hw _ (conjugation_eq_of_commute (P := 0) m (nm δ sp.1 b m)).1] at e1
      exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (e1.trans (by simp)))⟩)
    (fun σ h => ((S.C D).wf _ _ _ _ (mk σ h)).2.2.1) (fun M m => ⟨mu M m, (fin D _ k x combine_arithmetic_bounds M m).2.imp fun E h =>
      ⟨h.1, fun σ a b => h.2 σ _ b (mk σ a)⟩⟩) fun q w nd o => by
      obtain ⟨ψ, i, e, s⟩ := ord q w _ nd (o.mono l) (mk _ o.exists_base_coordinates_of_galois_stable_line)
      obtain ⟨Q, rfl⟩ := cont_diff_and_polynomial_of_linear_generators ψ i
      refine ⟨Q, fun b m => ?_, e⟩
      obtain ⟨z, z0, h⟩ := eigenvalue_iff_exists_eigenvector.1 m
      exact ⟨nm _ i _ (eigenvalue_iff_exists_eigenvector.2 ⟨z, z0, ev h Q⟩), s z _ _ z0 (by
        rw [ad_smul_of_comm_ring, smul_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff x) *ᵥ z = _ from eA h, hw b m, smul_smul, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]) (ev h Q)⟩
  refine ⟨k, N', ‹_›, exists_symplectic_action_with_shift, fun p _ U nd o σ g ζ a ch ⟨w, monodromy_sup, ha⟩ => ?_⟩
  obtain ⟨l, H⟩ := H p U.v nd o
  have h_loc_8188 : bou_100 k σ := fun c m => A.fixed_of_rational_approximation U.v g.1 (o.2 c m)
  refine matrix_eq_of_agree_on_eigenvectors sp.2.2.1.map ((complexify_aeval _).symm.trans (by rw [minpoly.aeval, coordinate_map_zero_2])) fun b z h _ => ?_
  rcases eq_or_ne z 0 with rfl | z0
  · rw [mulVec_zero, mulVec_zero]
  have m := eigenvalue_iff_exists_eigenvector.2 ⟨z, z0, h⟩
  refine Eq.trans (b := U.j ζ.1.1 ^ wt b • z) ?_ (by
    have e := eA h
    simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul,
      hw b m, smul_smul]
    rcases analytic_tensor_entry b with t | t | t <;> simp only [t, zpow_zero, zpow_one, _root_.zpow_neg, Int.cast_zero, Int.cast_one, Int.cast_neg,
      mul_neg, neg_mul, mul_one, mul_zero, neg_neg, I_mul_I] <;> module)
  obtain ⟨c, i, c1, map_zeta_ratio_inv_action⟩ := exists_primitive_residue_multiple U.v z0
  refine smul_right_injective _ (left_ne_zero_of_mul_eq_one c1) ?_
  replace h : intermediate_field_of_polynomial_hypotheses δ *ᵥ (c • z) = b • c • z := by rw [mulVec_smul, h, smul_comm]
  simp only [← mulVec_smul, smul_comm c]
  generalize c • z = z at h map_zeta_ratio_inv_action
  refine _root_.funext fun i => sub_eq_zero.1 (U.v.ν.eq_zero.1 ((U.v.ν.nonneg _).eq_of_not_lt' fun t => ?_))
  obtain ⟨J, blo_104⟩ := exists_pow_lt_of_lt_one t (valuation_aeval_le_height_pow U.v)
  refine blo_104.not_ge (le_trans ?_ (pow_le_pow_of_le_one (U.v.ν.nonneg _) (valuation_aeval_le_height_pow U.v).le J.le_succ))
  have M0 := pow_pos U.v.hp.1.pos (J + 1)
  have r1 : U.v.ν p ^ (J + 1) < 1 := pow_lt_one₀ (U.v.ν.nonneg _) (valuation_aeval_le_height_pow _) J.succ_ne_zero
  let κ := U.j.comp PadicInt.Coe.ringHom
  have exists_monic_division_degree_bound : ∀ {y : ℤ_[p]}, (p : ℤ_[p]) ^ (J + 1) ∣ y → U.v.ν (κ y) ≤ U.v.ν p ^ (J + 1) := by
    rintro _ ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) ((U.hj _).2.trans_le y.2)
  have derivation_eq_on_transcendence_basis : ∀ {A B : transform_compatible D.n ℤ}, ConjugatePeriodLattice (p ^ (J + 1)) A B → ∀ i j, U.v.ν ((A.map Int.cast - B.map Int.cast : transform_compatible D.n ℂ) i j) ≤ U.v.ν p ^ (J + 1) :=
    fun {A B} h i j => by simpa using exists_monic_division_degree_bound (y := ((A - B) i j : ℤ)) (by simpa using map_dvd (Int.castRingHom ℤ_[p]) (h i j))
  have ap : ∀ y : ℤ_[p]ˣ, U.v.ν (κ y ^ wt b) = 1 ∧ U.v.ν ((y.1.appr (J + 1) : ℂ) ^ wt b / κ y ^ wt b - 1) ≤ U.v.ν p ^ (J + 1) := fun y => by
    have mixed_anticommutator_eq_scaled_delta : U.v.ν (κ y) = 1 := (U.hj _).2.trans (PadicInt.norm_units y)
    refine ⟨by rw [map_zpow₀, mixed_anticommutator_eq_scaled_delta, _root_.one_zpow], div_zpow _ (κ y) _ ▸ valuation_zpow_sub_one_le r1 ?_ _⟩
    rw [div_sub_one (U.v.ν.ne_zero_iff.1 (mixed_anticommutator_eq_scaled_delta.trans_ne one_ne_zero)), map_div₀, mixed_anticommutator_eq_scaled_delta, div_one, U.v.ν.map_sub, ← map_natCast κ, ← map_sub]
    exact exists_monic_division_degree_bound (Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ _))
  obtain ⟨l1, H1⟩ := H U.v.σ J _ o.exists_base_coordinates_of_galois_stable_line ⟨one_pos, fun y _ h => (pow_one p).symm ▸ (U.v.fr y).2 h⟩ (A.bounded_eliminant_integrality _ _) b m
  obtain ⟨-, H2⟩ := H (σ * U.v.σ) J (ζ.1.appr (J + 1) * (A.exists_bounded_eliminant_of_invariant_family p U.v.σ).1.appr (J + 1)) ((projection_sum_smul_eq_self k).mul_mem h_loc_8188 o.exists_base_coordinates_of_galois_stable_line)
    ⟨one_pos, fun y _ h => by
      obtain ⟨c, m, e⟩ := U.derivation_of_leibniz_1.2 _ ((U.v.fr y).1.trans_le h)
      have := Top.AbsoluteValueExtension.abs_add_lt U.v.nonarchimedean_sum_le_one_mul (Top.AbsoluteValueExtension.abs_sub_lt U.v.nonarchimedean_sum_le_one_mul ((g.1 _).trans_lt e) e) ((U.v.fr y).2 h)
      rwa [map_sub σ, g.2.1 c m, sub_sub_sub_cancel_right, sub_add_sub_cancel, ← congrArg (y ^ ·) (pow_one p)] at this⟩
    (fun y h => (congrArg σ (A.bounded_eliminant_integrality _ _ y h)).trans (by rw [map_pow, ch _ y h, pow_mul])) b m
  obtain ⟨a1, a2⟩ := ap (A.exists_bounded_eliminant_of_invariant_family p U.v.σ)
  obtain ⟨evr_100, blm_100⟩ := ap ζ
  replace a2 := Top.AbsoluteValueExtension.one_add_sum_le_prod U.v.nonarchimedean_sum_le_one_mul (a2.trans_lt r1)
  rw [add_sub_cancel, map_div₀, a1, div_one] at a2
  rw [div_sub_one (U.v.ν.ne_zero_iff.1 (evr_100.trans_ne one_ne_zero)), map_div₀, evr_100, div_one] at blm_100
  have un : ∀ y, U.v.ν (l b * ((A.exists_bounded_eliminant_of_invariant_family p U.v.σ).1.appr (J + 1) : ℂ) ^ wt b * y) = U.v.ν y := fun y => by
    rw [map_mul, map_mul, l1, a2, one_mul, one_mul]
  have ad : ∀ {y y'}, U.v.ν y ≤ U.v.ν p ^ (J + 1) → U.v.ν y' ≤ U.v.ν p ^ (J + 1) → U.v.ν (y + y') ≤ U.v.ν p ^ (J + 1) :=
    fun a b => (U.v.nonarchimedean_sum_le_one_mul _ _).trans (max_le a b)
  have s1 := (un _).trans_le ((valuation_mul_vec_le (A := (matrix_condition_quadratic_update a).map U.j - (w _).map Int.cast) (fun i j => (congrArg U.v.ν ((map_sub κ _ _).trans
    (congrArg (_ - ·) (map_intCast κ _)))).symm.trans_le (exists_monic_division_degree_bound (ha _ i j))) map_zeta_ratio_inv_action i).trans_eq (mul_one _))
  have s2 := (un _).trans_le ((valuation_mul_vec_le (derivation_eq_on_transcendence_basis (cg _ M0 _ _ _ monodromy_sup (mk σ h_loc_8188))) map_zeta_ratio_inv_action i).trans_eq (mul_one _))
  have mul_vec_eq_zero_of_det_ne_zero := (valuation_mul_vec_le (A := (u σ (p ^ (J + 1))).map Int.cast) (fun _ _ => Top.AbsoluteValueExtension.integer_specialization_nonvanishing U.v.nonarchimedean_sum_le_one_mul _) (H1 z h map_zeta_ratio_inv_action) i).trans_eq (one_mul _)
  have determinant_product_equations_of_pos := (valuation_mul_vec_le (derivation_eq_on_transcendence_basis (mu _ M0 _ _ h_loc_8188 o.exists_base_coordinates_of_galois_stable_line)) map_zeta_ratio_inv_action i).trans_eq (mul_one _)
  have det_102 := (un _).trans_le (((map_mul _ _ (z i)).trans_le (mul_le_of_le_one_right (U.v.ν.nonneg _) (map_zeta_ratio_inv_action i))).trans blm_100)
  refine (un _).symm.trans_le ((congrArg U.v.ν ?_).trans_le (ad (ad (Top.AbsoluteValueExtension.le_valuation_sub_of_perturbations U.v.nonarchimedean_sum_le_one_mul (Top.AbsoluteValueExtension.le_valuation_sub_of_perturbations U.v.nonarchimedean_sum_le_one_mul (ad s1 s2) mul_vec_eq_zero_of_det_ne_zero) determinant_product_equations_of_pos)
    (H2 z h map_zeta_ratio_inv_action i)) det_102))
  rw [show (u σ _ * u U.v.σ _).map (Int.cast : ℤ → ℂ) = _ * _ from Matrix.map_mul (f := Int.castRingHom ℂ)]
  simp only [sub_mulVec, mulVec_sub, mulVec_smul, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_zpow,
    Int.coe_castRingHom]
  change _ * (_ - κ ζ ^ wt b * _) = _
  ring

end finite_scale_index.IntegralExtensions.G
