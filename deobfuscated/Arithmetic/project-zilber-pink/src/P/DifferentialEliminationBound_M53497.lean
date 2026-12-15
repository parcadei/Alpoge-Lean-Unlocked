import P.DerivationFrameBaseChange_M34427
import P.ExistsBoundedDegreeMap_M84066
import P.PolynomialRelationConditionHolds_M95707

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
open Matrix NumberField Module L finitary_prime_condition.MatrixAction B Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition subfield_descent_with_bounds intermediate_field_boundedness)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open indexed_polynomial_row.R (valuation_le_one_of_aut norm_embedding_le_mul_height_of_ne_zero witt_level_representation_bound linear_map_mem_of_span mul_vec_mem_of_span commutator_mem_of_ad_mem ex_mem_closed_unit_ball complexify_quadratic_matrix_mul_vec theta_data_image complexify_fixed_by_automorphism)
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open finite_scale_index.LT (rational_to_complex_linear ad_complexification_1 complexify_ad_mul_vec_2)
open polynomial_differentiation_condition_1 (com_124)
open scoped IntermediateField
open finitary_prime_condition (inv_smul_labelled_row_array ZeroFreePolydisc WeightedIrreducibilityBounds)
section
variable {n n' : ℕ} {a b : Type}
theorem exists_integral_scaling_of_algebraic_tuple {ι : Type} [Fintype ι] {z : ι → ℂ} (h : ∀ i, IsAlgebraic ℚ (z i)) : ∃ N : ℕ, 0 < N ∧ satisfies_polynomial_system_1 ((N : ℂ) • z) := by
  choose d d0 d1 using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h i)).exists_integral_multiple
  refine ⟨(∏ i, d i).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), fun i => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have := (d1 i).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this
theorem is_algebraic_of_constant_image {N : ℕ} {z : ℂ} (o : 0 < N) (h : IsIntegral ℤ (N * z)) : IsAlgebraic ℚ z :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (.of_mul (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 o.ne')) (isAlgebraic_natCast N) h.isAlgebraic)
theorem is_integral_of_coprime_multiples {M N : ℕ} {z : ℂ} (c : M.Coprime N) (p : IsIntegral ℤ (M * z)) (q : IsIntegral ℤ (N * z)) : IsIntegral ℤ z := by
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 c
  convert (p.smul u).add (q.smul w) using 1
  have := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at this
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul, this, one_mul]
theorem scaled_matrix_solution [Fintype b] {M N : ℕ} {A : Matrix a b ℂ} {x : b → ℂ} (p : inv_smul_labelled_row_array M A) (q : satisfies_polynomial_system_1 ((N : ℂ) • x)) :
    satisfies_polynomial_system_1 (((M * N : ℕ) : ℂ) • A *ᵥ x) := fun i => by
  rw [Nat.cast_mul, mul_smul, ← mulVec_smul, ← smul_mulVec]
  exact IsIntegral.sum _ fun j _ => (p i j).mul (q j)
theorem zeta_ratio_mem (A : transform_compatible n ℤ) : inv_smul_labelled_row_array 1 (com_124 (pairing_condition_of_abs_det_le A)) := fun i j => by simpa [com_124, pairing_condition_of_abs_det_le] using isIntegral_intCast (R := ℤ) (B := ℂ) (A i j)
theorem arithmetic_family_of_dvd (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) (v : Val ℂ) {M N : ℕ} {x : a → ℂ} (p : satisfies_polynomial_system_1 ((M : ℂ) • x)) (d : M ∣ N) (o : 0 < N) : finitary_prime_condition.Ari_100 v (v.ν N)⁻¹ x := fun i => by
  obtain ⟨c, rfl⟩ := d
  rw [← mul_one (_)⁻¹, le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 o.ne')), ← map_mul, Nat.cast_mul, mul_right_comm]
  exact (base_bound_of_witness 3).2.1 v _ ((p i).mul (isIntegral_natCast c))
open Polynomial in
theorem exists_idempotent_of_prime_components {δ : transform_compatible n ℚ} (s : (minpoly ℚ δ).Separable) : ∃ N : ℕ, 0 < N ∧ ∀ π ∈ Algebra.adjoin ℂ {com_124 δ}, π * π = π → inv_smul_labelled_row_array N π := by
  classical
  have local_congruence_of_intertwining := minpoly.monic (Matrix.isIntegral (com_124 δ))
  have exists_monic_division_degree_bound : minpoly ℂ (com_124 δ) ∣ (minpoly ℚ δ).map (algebraMap ℚ ℂ) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  generalize hT : (minpoly ℂ (com_124 δ)).roots.toFinset = T
  have definable_coordinate_bounds : ∀ z ∈ T, ∀ {P}, minpoly ℂ (com_124 δ) ∣ P → P.eval z = 0 := fun z m P d =>
    (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (hT ▸ m))).dvd d
  let 𝔸 := algebraicClosure ℚ ℂ
  have al : ∀ z ∈ T, z ∈ 𝔸 := fun z m => mem_algebraicClosure_iff.2 ⟨_, s.ne_zero, (eval_map_algebraMap _ z).symm.trans (definable_coordinate_bounds z m exists_monic_division_degree_bound)⟩
  let 𝓜 := 𝔸.toSubfield.toSubring.matrix.comap (aeval (com_124 δ) : ℂ[X] →ₐ[ℂ] _).toRingHom
  have c : ∀ z ∈ 𝔸, C z ∈ 𝓜 := fun z m i j => by
    show aeval (com_124 δ) (C z) i j ∈ 𝔸
    rw [aeval_C, algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem _]
  obtain ⟨N, o, h⟩ := exists_integral_scaling_of_algebraic_tuple (z := fun i : T × _ × _ => aeval (com_124 δ) (Lagrange.basis T id i.1) i.2.1 i.2.2) fun i =>
    mem_algebraicClosure_iff.1 (𝓜.prod_mem (fun z m => have := al z (Finset.mem_of_mem_erase m)
      mul_mem (c _ (inv_mem (sub_mem (al _ i.1.2) this))) (sub_mem (fun a b => Set.mem_of_eq_of_mem (congrFun₂ (aeval_X (R := ℂ) (com_124 δ)) a b)
        (SubfieldClass.ratCast_mem 𝔸 _)) (c _ this))) _ _)
  refine ⟨N, o, fun π m e i j => ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl⟩ := m
  change aeval _ P * aeval _ P = aeval _ P at e
  change IsIntegral ℤ (N * aeval (com_124 δ) P i j)
  rw [← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval ℂ (com_124 δ))] at e ⊢
  rw [Lagrange.eq_interpolate (s := T) (v := id) (f := P %ₘ _) (Set.injOn_id _) ((degree_modByMonic_lt _ local_congruence_of_intertwining).trans_eq (by
    rw [← hT, Multiset.toFinset_card_of_nodup (nodup_roots (s.map.of_dvd exists_monic_division_degree_bound)), IsAlgClosed.card_roots_eq_natDegree, degree_eq_natDegree local_congruence_of_intertwining.ne_zero])),
    Lagrange.interpolate_apply, map_sum, Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun z m => ?_
  have := definable_coordinate_bounds z m (minpoly.dvd _ _ ((map_sub _ _ _).trans (sub_eq_zero.2 ((map_mul _ _ _).trans e))))
  rw [eval_sub, eval_mul, sub_eq_zero] at this
  rw [map_mul, aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact IsIntegral.mul ((IsIdempotentElem.iff_eq_zero_or_one.1 this).elim (· ▸ isIntegral_zero) (· ▸ isIntegral_one)) (h (⟨z, m⟩, i, j))
variable {ψ : Matrix (Fin n') (Fin n) ℂ} {e : transform_compatible n ℂ}
theorem inv_mem_and_lie_automorphism (h : ∀ a, ψ *ᵥ a = 0 → e *ᵥ a = 0) (p : ∀ i j, IsAlgebraic ℚ (ψ i j)) (q : ∀ i j, IsAlgebraic ℚ (e i j)) :
    ∃ (X : Matrix (Fin n) (Fin n') ℂ) (N : ℕ), X * ψ = e ∧ 0 < N ∧ inv_smul_labelled_row_array N X := by
  obtain ⟨f, hf⟩ := ψ.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := f.exists_extend
  have k : e * LinearMap.toMatrix' g * ψ = e := ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, LinearMap.toMatrix'_mulVec]
    exact h _ ((mulVec_sub _ _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hf ⟨_, a, rfl⟩))))
  generalize e * LinearMap.toMatrix' g = X at k
  let 𝔸 := algebraicClosure ℚ ℂ
  obtain ⟨φ, u⟩ := (Algebra.linearMap 𝔸 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨N, o, z⟩ := exists_integral_scaling_of_algebraic_tuple (z := fun i : _ × _ => φ (X i.1 i.2)) fun i => mem_algebraicClosure_iff.1 (φ _).2
  refine ⟨X.map fun x => φ x, N, Matrix.ext fun i j => ?_, o, fun i j => z (i, j)⟩
  refine Eq.trans ?_ (congrArg Subtype.val (LinearMap.congr_fun u ⟨_, mem_algebraicClosure_iff.2 (q i j)⟩))
  show _ = (φ (e i j) : ℂ)
  rw [← k, mul_apply, mul_apply, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_comm, mul_comm (X i x)]
    exact (congrArg Subtype.val (φ.map_smul ⟨_, mem_algebraicClosure_iff.2 (p x j)⟩ (X i x))).symm
theorem valuation_eq_one_of_not_dvd_2 (v : Val ℂ) (N : ℕ) : v.ν N ≤ 1 := v.nonarchimedean_sum_le_one_mul.apply_natCast_le_one (by simp) (by simp)
theorem pairing_bound_of_geometric_decay {v : Val ℂ} {W G π : transform_compatible n ℂ} {π' : transform_compatible n' ℂ} {u} {d : ℕ} {r s : ℝ} (h : ψ * W * π = π' * (ψ * W)) (s1 : 1 ≤ s) (tendsto_inv_pow_at_top_zero : 0 ≤ r)
    (o : s * (r * (s * s)) ≤ 1) (a : SeparatingLevelCoordinates v s ψ) (b : SeparatingLevelCoordinates v s π) (c : SeparatingLevelCoordinates v r (W - G)) (f : SeparatingLevelCoordinates v 1 ((d : ℂ) • π')) (p : finitary_prime_condition.Ari_100 v s u)
    (q : finitary_prime_condition.Ari_100 v 1 (ψ *ᵥ G *ᵥ u)) : finitary_prime_condition.Ari_100 v 1 ((d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u) := by
  have s0 := one_pos.le.trans s1
  have t : ∀ {u}, finitary_prime_condition.Ari_100 v (s * s) u → finitary_prime_condition.Ari_100 v 1 (ψ *ᵥ (W - G) *ᵥ u) := fun p i =>
    (a.exi_110 (c.exi_110 p tendsto_inv_pow_at_top_zero (by positivity)) s0 (by positivity) i).trans o
  have k : ψ *ᵥ W *ᵥ π *ᵥ u = π' *ᵥ ψ *ᵥ W *ᵥ u := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, h]
  rw [show (d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u = ((d : ℂ) • π') *ᵥ (ψ *ᵥ G *ᵥ u + ψ *ᵥ (W - G) *ᵥ u) + -(d : ℂ) • ψ *ᵥ (W - G) *ᵥ π *ᵥ u by
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub, add_sub_cancel, smul_mulVec, k]; module]
  refine finitary_prime_condition.Ari_100.add (one_mul (1 : ℝ) ▸ f.exi_110 (q.add (t fun i => (p i).trans (le_mul_of_one_le_left s0 s1))) one_pos.le one_pos.le) fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, v.ν.map_neg]
  exact (mul_le_of_le_one_left (v.ν.nonneg _) (valuation_eq_one_of_not_dvd_2 v d)).trans (t (b.exi_110 p s0 s0) i)
variable {l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n} {L' : IntegralLieBracket n'}
theorem commute_map_of_commute (κ : ℚ_[l] →+* ℂ) {p : ℕ} {w W} (h : EventuallyRingHom p w W) (o : ∀ j, Ari_100 p (3 * l ^ j))
    (c : ∀ M, Ari_100 p M → Commute (com_124 (pairing_condition_of_abs_det_le (w M).1)) e) : Commute (W.map κ) e := by
  have t : ∀ {A B : transform_compatible n ℂ}, Commute A e → (∀ i j, B i j = A i j) → Commute B e := fun a b => Matrix.ext b ▸ a
  let V : Submodule ℚ_[l] (transform_compatible n ℚ_[l]) := ⟨⟨⟨{A | Commute (A.map κ) e}, fun a b => t (a.add_left b) fun _ _ => map_add κ _ _⟩,
    t (.zero_left e) fun _ _ => map_zero κ⟩, fun c A a => t (a.smul_left (κ c)) fun _ _ => map_mul κ _ _⟩
  refine V.closed_of_finiteDimensional.mem_of_tendsto (x := W) (b := atTop) (f := fun j => complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w (3 * l ^ j)).1)) (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))) (.of_forall fun j => t (c _ (o j)) fun _ _ => map_ratCast κ _)
  simpa [norm_sub_rev] using (h _ (o j) a b).trans (padic_norm_le_of_dvd_1 (dvd_mul_left _ _))
theorem exists_ad_intertwining_of_power_intertwining {g : transform_compatible n ℚ_[l]} {g' : transform_compatible n' ℚ_[l]} (p : ∃ A, RationalMatrixFamilyBounds L g A) (q : ∃ A, RationalMatrixFamilyBounds L' g' A) {m : ℕ} (o : 0 < m) :
    ∃ A A', RationalMatrixFamilyBounds L g A ∧ RationalMatrixFamilyBounds L' g' A' ∧ ∀ (β : Matrix _ _ ℚ_[l]) a, (∀ j, g' ^ (m * j) *ᵥ β *ᵥ a = β *ᵥ g ^ (m * j) *ᵥ a) →
      ad L' ℚ_[l] A' *ᵥ β *ᵥ a = β *ᵥ ad L ℚ_[l] A *ᵥ a := by
  obtain ⟨⟨A, i, i0, p⟩, A', j, eventually_eq_of_equal_invariants, q⟩ := And.intro p q
  have p := normalized_power_multiple_tendsto (h := g ^ i) (by simpa only [← pow_mul] using p) (m * j)
  have q := normalized_power_multiple_tendsto (h := g' ^ j) (by simpa only [← pow_mul] using q) (m * i)
  simp only [← pow_mul, ← mul_assoc, ← ad_smul_of_comm_ring] at p q
  refine ⟨_, _, ⟨_, by positivity, p⟩, ⟨_, by positivity, q⟩, fun β a h => tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp q) (Tendsto.congr (fun k => ?_)
      (((continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp p))⟩
  simp only [Function.comp, id, smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, one_mulVec]
  rw [show j * m * i * l ^ k = m * (i * j * l ^ k) by ring, h, show i * m * j * l ^ k = m * (i * j * l ^ k) by ring]
end
open finitary_prime_condition.subspace_weight (inj valuation_bound_polynomial_eval projective_bound_of_coeff_le)
open indexed_polynomial_row.R (invariant_lie_subalgebra_of_reduction exists_local_bound_of_lie_factor_iso)
section
variable {D : IsHypersurfacePresentation} {U 𝔱 : RootCorootAxioms D.n} {y x : complex_coordinate_condition D.n ℝ}
theorem weighted_submodule_dimension_le (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (t : D.ultrafilter_bounded U y) (u : U ≤ D.subobject_of_weighted_submodule y) : exists_spanning_field_generators D.L (D.subobject_of_weighted_submodule y) ≤ exists_spanning_field_generators D.L U := fun a p => by
  have b : D.subobject_of_weighted_submodule y ≤ exists_spanning_field_generators D.L U := sInf_le ⟨fun x p x' q => mem_normalizer_iff_1.2 fun b r => by
    rw [ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (mem_normalizer_iff_1.1 p _ (mem_normalizer_iff_1.1 q b r)) (mem_normalizer_iff_1.1 q _ (mem_normalizer_iff_1.1 p b r)), mem_real_span_of_rational_duals.2 fun φ => mem_normalizer_iff_1.2
      ((indexed_polynomial_row.R.lie_compatible_iff_le_normalizer.1 t.1).2.2 φ)⟩
  refine mem_normalizer_iff_1.2 (((lie_normalizer_reduction_1 D U y).2 t).2.1.ge.trans (Submodule.span_le (p := U.comap (mulVecLin _)).2 ?_))
  rintro _ ⟨x, q, x', r, rfl⟩
  have := add_mem (mem_normalizer_iff_1.1 (b (mem_normalizer_iff_1.1 p x (u q))) x' r) (neg_mem (mem_normalizer_iff_1.1 (b (mem_normalizer_iff_1.1 p x' (u r))) x q))
  rwa [← ad_mul_vec_eq_neg_swap, ← exists_section_derivative_matrix] at this
theorem homogenize_mul_2 {α β : transform_compatible D.n ℚ} (p : D.Hom D α) (q : D.Hom D β) : D.Hom D (α * β) := ⟨SurjectiveParabolicLieEndomorphism.mul p.1 q.1, fun y h =>
  Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) (matrix_transform_mul_1 α β)).trans (mulVec_mulVec _ _ _).symm) (p.2 _ (q.2 y h))⟩
theorem fixed_space_ideal_condition {A A' : transform_compatible D.n ℤ} {δ : transform_compatible D.n ℚ} {N : ℕ} (h : D.Hom D (pairing_condition_of_abs_det_le A)) (h' : D.Hom D (pairing_condition_of_abs_det_le A')) (e : pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le A' = 1)
    (t : D.SmallRangeSequence 𝔱 x ∧ D.exists_common_valuation_denominator 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) (d : polynomial_ideal_point_set_condition N δ) {h_arg_1795 δ'} (p : 𝔱.map (pairing_condition_of_abs_det_le A).mulVecLin = h_arg_1795)
    (q : pairing_condition_of_abs_det_le A * δ * pairing_condition_of_abs_det_le A' = δ') : minpoly ℚ δ' = minpoly ℚ δ ∧ (D.SmallRangeSequence h_arg_1795 (exists_positive_trace_ratio (pairing_condition_of_abs_det_le A) *ᵥ x) ∧ D.exists_common_valuation_denominator h_arg_1795 = h_arg_1795 ∧ ∀ a, a ∈ h_arg_1795 ↔ δ' *ᵥ a = a) ∧
      polynomial_ideal_point_set_condition N δ' ∧ finrank ℚ 𝔱 = finrank ℚ h_arg_1795 := by
  subst p q
  obtain ⟨is_compatible_lie_extension, d0, P, Q, hP, hQ⟩ := d
  have z : ∀ X, pairing_condition_of_abs_det_le (A * X * A') = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le X * pairing_condition_of_abs_det_le A' := fun X => (finitary_prime_condition.TwoPointTestFunction.map_int_matrix_mul_1 ℚ _ _).trans (congrArg (· * _) (finitary_prime_condition.TwoPointTestFunction.map_int_matrix_mul_1 ℚ _ _))
  generalize pairing_condition_of_abs_det_le A = g, pairing_condition_of_abs_det_le A' = g' at *
  have e' := mul_eq_one_comm.1 e
  have v : ∀ b, g *ᵥ g' *ᵥ b = b := fun b => by rw [mulVec_mulVec, e, one_mulVec]
  have v' : ∀ b, g' *ᵥ g *ᵥ b = b := fun b => by rw [mulVec_mulVec, e', one_mulVec]
  have m : ∀ b, b ∈ 𝔱.map g.mulVecLin ↔ g' *ᵥ b ∈ 𝔱 := fun b => ⟨fun ⟨c, u, f⟩ => f ▸ Set.mem_of_eq_of_mem (v' c) u, fun u => ⟨_, u, v b⟩⟩
  have j : Function.Injective g.mulVec := Function.LeftInverse.injective v'
  refine ⟨minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct (⟨g, g', e, e'⟩ : (transform_compatible _ ℚ)ˣ))) δ,
    ⟨⟨h.2 x t.1.1, fun a u b w => (m _).2 (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion h'.1 a b ▸ t.1.2.1 _ ((m a).1 u) _ ((m b).1 w)), (map_mem_of_generators_mem g).ge ⟨x, t.1.2.2, rfl⟩⟩,
    Submodule.ext fun b => ⟨fun u => (m b).2 (t.2.1.le (mem_matrix_centralizer_iff.2 fun z w => j ?_)), fun u => mem_matrix_centralizer_iff.2 fun z w => ?_⟩, fun b => ?_⟩,
    ⟨is_compatible_lie_extension, by rwa [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul], _, _, (z P).trans ?_, (z Q).trans ?_⟩,
    (Submodule.equivMapOfInjective g.mulVecLin j 𝔱).finrank_eq⟩
  · rw [SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion h.1, v, mulVec_zero]; exact mem_matrix_centralizer_iff.1 u _ ⟨z, w, rfl⟩
  · rw [← v (_ *ᵥ b), SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion h'.1, mem_matrix_centralizer_iff.1 (t.2.1.ge ((m b).1 u)) _ ((m z).1 w), mulVec_zero]
  · rw [m, t.2.2, ← j.eq_iff, v, mulVec_mulVec, mulVec_mulVec]
  · rw [hP, mul_smul_comm, smul_mul_assoc]
  · rw [hQ, mul_smul_comm, smul_mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_right_inv e', mul_assoc]
theorem spec_map_stalk_comp {n : ℕ} {A : transform_compatible n ℂ} {z} : z ∈ spectrum ℂ A ↔ ∃ b ≠ 0, z • b = A *ᵥ b := by
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, sub_mulVec,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero]
theorem minimal_relation_of_independent_eval (wf : AdmissibleHeightParameters) {e K} (s : finitary_prime_condition.WeightedIrreducibilityBounds D.L e) (c : PairedAnticommutationRelations D.L e (exists_unique_adic_variable_lift e 𝔱)) (f : ProjectiveThetaUniformization D.L e (exists_unique_adic_variable_lift e 𝔱) K) {g : transform_compatible D.n ℚ} (h : SurjectiveParabolicLieEndomorphism D.L g)
    (o : IsUnit (com_124 g)) (k : Commute (com_124 g) e) : root_algebra_compatibility D K e (𝔱.map g.mulVecLin) := fun ν m₀ e1 h_loc_2383 sp a u₀ => by
  have on := (linear_map_mem_of_span (W := 𝔱.map g.mulVecLin) (S := (exists_uniform_bound_of_small_sq_integral 𝔱).map (com_124 g).mulVecLin)).2 fun _ ⟨a, u, e⟩ => e ▸ ⟨_, ex_mem_closed_unit_ball u, complexify_quadratic_matrix_mul_vec g a⟩
  have j := mulVec_injective_iff_isUnit.2 o
  obtain ⟨⟨ν, m, rfl⟩, a, u, rfl⟩ := And.intro (on m₀) (on u₀)
  have t : ∀ b, e *ᵥ com_124 g *ᵥ b = com_124 g *ᵥ e *ᵥ b := fun b => by rw [mulVec_mulVec, mulVec_mulVec, k.eq]
  replace e1 : e *ᵥ ν = ν := j ((t ν).symm.trans e1)
  have n : ν ∈ sq_le_sum_norm_pow_sq D.L e (exists_unique_adic_variable_lift e 𝔱) := ⟨⟨ν, m, e1⟩, fun z hz => by
    obtain ⟨b, exi_122, q⟩ := spec_map_stalk_comp.1 hz
    by_cases w : e *ᵥ b = 0
    · rw [← mulVec_mulVec, w, mulVec_zero] at q
      exact ⟨0, ((smul_eq_zero.1 q).resolve_right exi_122).trans Rat.cast_zero.symm⟩
    refine sp z (spec_map_stalk_comp.2 ⟨com_124 g *ᵥ e *ᵥ b, fun r => w (j (r.trans (mulVec_zero _).symm)),
      Eq.trans ?_ ((map_ad_intertwining (Rat.castHom ℂ) h).exists_integral_commutator_expansion _ _)⟩)
    rw [← mulVec_smul, ← mulVec_smul, q, mulVec_mulVec b, ← mul_assoc, ← s.2.2.1 ν e1, mul_assoc, s.1, ← mulVec_mulVec]; rfl⟩
  obtain ⟨_, w⟩ := wf D.n
  refine Set.mem_of_eq_of_mem (t a) (Submodule.mem_comap (f := (com_124 g).mulVecLin).1 (Submodule.span_le.2 ?_
    ((w D.L e _ (killing_det_ne_zero D.mem) s c).2.1 ν n.1 (fun r => h_loc_2383 (r.symm ▸ map_zero _)) ⟨a, u, rfl⟩)))
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨τ, t1, -, t2⟩ := f ω hω
  have := t2 ν n
  rw [one_mulVec, one_mulVec] at this
  exact Submodule.subset_span ⟨τ, mem_stabilizer_iff_1.1 t1, ((theta_data_image τ _ ν).trans (by rw [complexify_fixed_by_automorphism, this]; rfl)).symm⟩
end
theorem differential_elimination_bound {S : DerivationEmbeddingInvariance} (lv : F.CanonicalHeights_1) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (determinant_equations_of_frame : continuous_measure_bound_1) (val : prime_field_principle) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (log : polynomial_relation_condition_18) (wf : AdmissibleHeightParameters) (ta : root_coroot_compatibility_3) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (uniform_bounds_of_certificates : algebraic_ratio_approximation)
    (gen : product_locus_dimension_bound_1) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) : number_field_valuation_compatibility_2 S := fun valuation_specialization_of_integral_generator ty D' D => by
  refine ⟨1, ?_⟩
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex exists_ring_maps_with_nilpotent_images ev ⟨projection_eq_of_bracket_eq_zero, r₀, γ, c, f, δ₁, mk, transcendence_basis_specialization_step, -, exists_subst_hom_preserving_constant, kronecker_mul_vec_apply_1, -⟩ transform_polynomial_pair integral_matrix_hypotheses_of_growth m0 H M exists_uniform_length_of_degree_growth
  rw [ev] at mk
  rw [pow_one]
  have h_mem_1071 := gp.eventually_common_zero_condition.1.1
  obtain ⟨cont_diff_at_smul_fderiv_apply, ae, ce, -, option_elim_comp_1, ge⟩ := (uniform_bounds_of_certificates D U y h_mem_1071).2.2 e exists_ring_maps_with_nilpotent_images.fac.1
  obtain ⟨_, adjoin_image_eq_top_of_base_change⟩ := gen D
  obtain ⟨g1, -, g2, lift_compatibility_of_intertwining⟩ := adjoin_image_eq_top_of_base_change y U t B gp (ty D U y gp.eventually_common_zero_condition.1).1
  have matrix_reduction_of_auxiliary_bounds : D.exists_common_valuation_denominator 𝔱 = 𝔱 := Submodule.ext fun b => mem_matrix_centralizer_iff.trans (transcendence_basis_specialization_step.tor.2.1 b).symm
  obtain ⟨N, prime_power_coordinate_2, exi_145⟩ := transcendence_basis_specialization_step.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N transcendence_basis_specialization_step.tor.1 matrix_reduction_of_auxiliary_bounds transcendence_basis_specialization_step.reg.1 exi_145 transcendence_basis_specialization_step.tor.2.2
  obtain ⟨⟨ArithmeticProjectorData⟩, operator_relations_of_anticommutation, -⟩ := weighted_monomial_mem D U y e 𝔱 _ _ _ _ h_mem_1071 exists_ring_maps_with_nilpotent_images.fac.1 T (exists_subst_hom_preserving_constant.trans (sup_le_sup_left inf_le_left _))
  clear adjoin_image_eq_top_of_base_change tt T
  have zero_free_polydisc_iff_ring_bifiltration := projective_bound_of_coeff_le exists_ring_maps_with_nilpotent_images h_mem_1071.1.2.1 (invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h_mem_1071) (invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 ex.1)
  have hw : ∀ γ ∈ D.norm_kronecker_eq_mul 3, D.Hom D (pairing_condition_of_abs_det_le γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have bounded_weighted_family_estimate : ∀ M, Ari_100 p M → Commute (com_124 (pairing_condition_of_abs_det_le (w M).1)) e := fun M u => ge _ (transcendence_basis_specialization_step.cyclotomic_exponents_compatible M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.aev_100 _).comap (pairing_condition_of_abs_det_le (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, mem_subfield_of_algebraic_sequence, rfl⟩
      exact Submodule.subset_span ⟨_, (kronecker_mul_vec_apply_1 M u).2 a u1, _, (kronecker_mul_vec_apply_1 M u).2 b mem_subfield_of_algebraic_sequence, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (hw _ (transcendence_basis_specialization_step.cyclotomic_exponents_compatible M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : PadicComplexValuation l), l ≠ p → ∃ W : transform_compatible D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, Ari_100 p M → SeparatingLevelCoordinates u.toVal (u.ν M) (W - com_124 (pairing_condition_of_abs_det_le (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {com_124 δ}, π * π = π →
        ∃ π' : transform_compatible D'.n ℂ, SeparatingLevelCoordinates u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := adjoint_transform_sub_valuation_le D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ projection_eq_of_bracket_eq_zero mk transcendence_basis_specialization_step l lp
    have eta_100 := log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := exists_ad_intertwining_of_power_intertwining eta_100.1 (log _ _ l _ ⟨_, D'.mem⟩ (mem_level_three_of_related R' l σ)).1 m0
    obtain ⟨id, weierstrass_invariants_and_torsion_mem⟩ := integral_matrix_hypotheses_of_growth.2 l u A' lp a2
    replace weierstrass_invariants_and_torsion_mem := weierstrass_invariants_and_torsion_mem U' ex
    have cm := commute_map_of_commute u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 projection_eq_of_bracket_eq_zero.ne).mul_left ((cp l lp).pow_left j)⟩) bounded_weighted_family_estimate
    have hm := map_ad_intertwining u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, exists_spanning_field_generators D.L (D.subobject_of_weighted_submodule y) ≤ exists_spanning_field_generators D.L V → u.κ ∘ A ∈ exists_spanning_field_generators D.L (exists_uniform_bound_of_small_sq_integral V) := fun h => mem_extended_span_iff.2 (Submodule.span_mono (Set.image_mono h)
      (mem_extended_span_iff.1 (mem_normalizer_iff_1.2 (map_matrix_ad u.κ A ▸ mul_vec_mem_of_mem_adjoin_1 (completion_limit_of_lie_relations (valuation_matrix_aeval R mk) (valuation_specialization_of_integral_generator D _ y γ _ mk (small_range_sequence_of_det h_mem_1071.1.1)) u.κ) (mul_vec_mem_of_mem_adjoin u.κ (eta_100.2 A a1).1)))))
    have evr_100 : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ad D'.L ℂ (u.κ ∘ A') *ᵥ com_124 β *ᵥ a = com_124 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (linear_map_mem_of_span (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (com_124 β).mulVecLin).eqLocus ((com_124 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (map_mod_principal β) (coordinate_lift_mul_vec a) fun j => (congrArg (_ *ᵥ ·) (finitary_prime_condition.MatrixAction.map_matrix_mul_vec (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [finitary_prime_condition.MatrixAction.map_matrix_mul_vec, map_matrix_ad, complex_coordinate_lift, show (map_mod_principal β).map u.κ = com_124 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have blm_100 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := option_elim_comp_1.ge ⟨z, rfl⟩
      have power_growth_estimate_of_le_pow := ce _ (n0 (commutator_stable_iff_exists_lie_element lie_normalizer_reduction_1 h_mem_1071 gp.eventually_common_zero_condition.1.2.1))
      rw [← valuation_bound_polynomial_eval exists_ring_maps_with_nilpotent_images.psi.1 q, exists_ring_maps_with_nilpotent_images.psi.2 a h, mulVec_mulVec, ((uniform_bounds_of_certificates D' U' y' ex.1).2.2 e' exists_ring_maps_with_nilpotent_images.fac.2).2.2.1 _ weierstrass_invariants_and_torsion_mem.1, ← mulVec_mulVec, evr_100 a h,
        ← exists_ring_maps_with_nilpotent_images.psi.2 _ (mem_normalizer_iff_1.1 (n0 (weighted_submodule_dimension_le lie_normalizer_reduction_1 h_mem_1071 gp.eventually_common_zero_condition.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact valuation_bound_polynomial_eval exists_ring_maps_with_nilpotent_images.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← power_growth_estimate_of_le_pow, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (determinant_equations_of_frame _ _ D.L D'.L _ ArithmeticProjectorData e e' (ψ * W.map u.κ) (com_124 δ) _ (killing_det_ne_zero D.mem)
      ⟨cont_diff_at_smul_fderiv_apply, zero_free_polydisc_iff_ring_bifiltration.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (mem_normalizer_iff_1.2 (commutator_mem_of_ad_mem (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, exists_subst_hom_preserving_constant u, b, le_sup_left (a := map_aeval_eq_zero_of_ker_le D U) v, rfl⟩)) s hs)), (linear_map_mem_of_span (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (complexify_quadratic_matrix_mul_vec δ a).trans (congrArg _ ((transcendence_basis_specialization_step.tor.2.2 a).1 h))) hs, weierstrass_invariants_and_torsion_mem.2.2 _ (exists_ring_maps_with_nilpotent_images.fac.2.2.2.prop.2.1 (zero_free_polydisc_iff_ring_bifiltration.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (map_ad_intertwining (Rat.castHom ℂ) transcendence_basis_specialization_step.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← complex_linear_map_eq_complexification u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, exists_ring_maps_with_nilpotent_images.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), zero_free_polydisc_iff_ring_bifiltration.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, zero_free_polydisc_iff_ring_bifiltration.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine blm_100 _ ((mulVec_mulVec _ _ _).trans (mul_vec_mem_of_span (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← complex_coordinate_lift u.κ, ← finitary_prime_condition.MatrixAction.map_matrix_mul_vec]
    exact (ad_map_eq_zero_iff _).2 (ad_mul_vec_eq_zero_of_fixed a1 (fx a h))
  obtain ⟨N₁, n1, map_zeta_ratio_inv_action⟩ := exists_idempotent_of_prime_components transcendence_basis_specialization_step.sep.1
  obtain ⟨N₂, power_growth_estimate_of_le_pow, _, determinant_product_equations_of_fintype⟩ := exists_local_bound_of_lie_factor_iso lie_normalizer_reduction_1 h_mem_1071 ex.1 exists_ring_maps_with_nilpotent_images 1
  rw [one_pow, mul_one] at determinant_product_equations_of_fintype
  obtain ⟨X, N₃, hX, polynomial_bound_by_sixth_power, unit_equation_ratio_height_le⟩ := inv_mem_and_lie_automorphism (inj zero_free_polydisc_iff_ring_bifiltration) (fun i j => is_algebraic_of_constant_image power_growth_estimate_of_le_pow (determinant_product_equations_of_fintype i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, leibniz_defect_le_1⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have scaled_observable_family := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have h_le_7753 : Ari_100 p (M * M₁) := ⟨mul_pos exists_uniform_length_of_degree_growth.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), exists_uniform_length_of_degree_growth.2.1.mul_right _, exists_uniform_length_of_degree_growth.2.2.mul_left scaled_observable_family⟩
  obtain ⟨hg, cg, st, kronecker_mul_vec_apply_1, lc⟩ := And.intro (transcendence_basis_specialization_step.cyclotomic_exponents_compatible _ h_le_7753).1 (And.intro (bounded_weighted_family_estimate _ h_le_7753) (And.intro (transcendence_basis_specialization_step.step _ h_le_7753) (And.intro (kronecker_mul_vec_apply_1 _ h_le_7753).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ h_le_7753))))))
  clear loc bounded_weighted_family_estimate
  generalize w (M * M₁) = g at *
  have e1 : pairing_condition_of_abs_det_le g.1 * pairing_condition_of_abs_det_le g⁻¹.1 = 1 := (lift_mul_inv_and_inv_mul g).1
  have mm : ∀ A B : transform_compatible D.n ℚ, com_124 (A * B) = com_124 A * com_124 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have spe_100 : com_124 (pairing_condition_of_abs_det_le g.1) * com_124 (pairing_condition_of_abs_det_le g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have invariant_form_functional := IsUnit.of_mul_eq_one _ spe_100
  obtain ⟨mp, t1, t2, matrix_submodule_bound_combined⟩ := fixed_space_ideal_condition (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨transcendence_basis_specialization_step.tor.1, matrix_reduction_of_auxiliary_bounds, transcendence_basis_specialization_step.tor.2.2⟩ exi_145 rfl rfl
  have sum_mul_map_sub_sum : 𝔱.map (pairing_condition_of_abs_det_le g.1).mulVecLin ≤ map_aeval_eq_zero_of_ker_le D U ⊔ scaled_matrix_product_expansion D U t := Submodule.map_le_iff_le_comap.2 fun a h => kronecker_mul_vec_apply_1 a (exists_subst_hom_preserving_constant h)
  rw [← local_approximation_bound.action_matrix_mul_vec] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨homogenize_mul_2 (homogenize_mul_2 (hw _ hg) transcendence_basis_specialization_step.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ matrix_submodule_bound_combined ▸ transcendence_basis_specialization_step.sep⟩,
    lift_compatibility_of_intertwining _ ⟨t1.1.1, g1.1.2.1, derivation_residue_set_le_iff.2 sum_mul_map_sub_sum t1.1.2.2⟩, sum_mul_map_sub_sum⟩, ⟨d, by omega, integral_matrix_hypotheses_of_growth.1, j, fun π hπ e2 a norm_sub_real_le_one_add_im i => ?_⟩,
    minimal_relation_of_independent_eval wf cont_diff_at_smul_fderiv_apply operator_relations_of_anticommutation transform_polynomial_pair (hw _ hg).1 invariant_form_functional cg, witt_level_representation_bound st.2 (by omega) (dvd_mul_right _ _), witt_level_representation_bound st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := semiconj_lift_adjoin (W := com_124 (pairing_condition_of_abs_det_le g.1)) (𝒜 := Algebra.adjoin ℂ {com_124 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 spe_100, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := invariant_form_functional.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have graded_coordinate_value := scaled_matrix_solution (zeta_ratio_mem g⁻¹.1) (scaled_matrix_solution (N := 1) unit_equation_ratio_height_le (by rwa [Nat.cast_one, one_smul]))
  have sum_imaginary_smul_eq := hn ▸ scaled_matrix_solution determinant_product_equations_of_fintype (scaled_matrix_solution (zeta_ratio_mem g.1) (scaled_matrix_solution (map_zeta_ratio_inv_action π₀ h0 e0) graded_coordinate_value)) i
  have com_109 : com_124 (pairing_condition_of_abs_det_le g.1) *ᵥ com_124 (pairing_condition_of_abs_det_le g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, spe_100, one_mulVec, mulVec_mulVec, hX]
  generalize com_124 (pairing_condition_of_abs_det_le g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, com_124 (pairing_condition_of_abs_det_le g.1) = G at graded_coordinate_value sum_imaginary_smul_eq com_109 sc invariant_form_functional cg lc
  have shifted_commutator_sandwich_eq_zero : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (base_bound_of_witness 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u projection_eq_of_bracket_eq_zero.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, exists_ring_maps_with_nilpotent_images.psi.1])
    have r : e * π * e = e * π := invariant_form_functional.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact valuation_bound_polynomial_eval exists_ring_maps_with_nilpotent_images.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, com_109, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', coordinate_mul_j_mem_adjoin⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (is_algebraic_of_constant_image n0 sum_imaginary_smul_eq)) fun l _ u lp => by
    obtain ⟨W, -, -, galois_valuation_estimate, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, leibniz_defect_le_1, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (valuation_eq_one_of_not_dvd_2 u.toVal _) (u.ν.nonneg _)
    refine pairing_bound_of_geometric_decay q ((one_le_inv₀ s0).2 (valuation_eq_one_of_not_dvd_2 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => arithmetic_family_of_dvd base_bound_of_witness _ (determinant_product_equations_of_fintype i) ⟨_, hn⟩ n0)
      (fun i => arithmetic_family_of_dvd base_bound_of_witness _ (map_zeta_ratio_inv_action π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) galois_valuation_estimate a1 (arithmetic_family_of_dvd base_bound_of_witness _ graded_coordinate_value ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (base_bound_of_witness 3).2.1 _ _ (by rw [com_109, mulVec_mulVec, exists_ring_maps_with_nilpotent_images.psi.1]; exact norm_sub_real_le_one_add_im i)) i
    field_simp
    exact s1
  rw [shifted_commutator_sandwich_eq_zero]
  simp only [Pi.smul_apply, smul_eq_mul] at sum_imaginary_smul_eq coordinate_mul_j_mem_adjoin ⊢
  refine is_integral_of_coprime_multiples (scaled_observable_family.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul sum_imaginary_smul_eq using 1
    have := congrArg (Nat.cast : ℕ → ℂ) leibniz_defect_le_1
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul coordinate_mul_j_mem_adjoin using 1
    push_cast
    ring
end finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
