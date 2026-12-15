import P.ExistsPrimeLeOfDerivativeDetNotMem_M93313
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.MemOfCoordinateExtension_M95504

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.ConjugateIntegralOrder
open MvPolynomial finite_scale_index PeriodDomainRepresentation
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (FilteredMatrixExpansion complex_point_set)
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization arithmetic_lie_lift coordinate_estimate_eq coordinate_estimates_map)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}

def infinite_place_condition_1 : Prop := ∀ g, SiegelGeometry.ThresholdIndexedPath fun M => ∀ r, ∃ c : ℕ, ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, TorusCoordinateRealization M T k y →
  ∃ (𝔥 : SiegelGeometry.Lie (g + r)) (N : ℕ), is_admissible_matrix.SmallRangeSequence 𝔥 T ∧ 𝔥 ≤ arithmetic_lie_lift ⊥ T ∧ is_admissible_matrix.PolynomialExpressionBound 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
theorem field_bound_of_correspondence_growth (l : is_admissible_matrix.ComplexMatrixIdentities) (h : is_admissible_matrix.galois_equivariant_correspondence_growth.uniform_height_bound_condition_2) : infinite_place_condition_1 := fun g => is_admissible_matrix.ThresholdIndexedPath.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (is_admissible_matrix.galois_equivariant_correspondence_growth.witt_lift_le_arithmetic_lift l is_admissible_matrix.galois_equivariant_correspondence_growth.orthogonal_splitting_bot p.1).1, le_rfl, u⟩
theorem field_bound_of_equivariant_growth (l : is_admissible_matrix.ComplexMatrixIdentities) (h : is_admissible_matrix.galois_equivariant_correspondence_growth.number_field_place_bound_2) : infinite_place_condition_1 := fun g => is_admissible_matrix.ThresholdIndexedPath.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p => by
  obtain ⟨𝔥, N, a, b, c⟩ := h T k y p
  refine ⟨𝔥, N, a, le_inf (fun A m => ?_) fun A m => (is_admissible_matrix.galois_equivariant_correspondence_growth.theta_elimination_iff l).2 (a.2.1 A m), c⟩
  rw [is_admissible_matrix.witt_lie_lift, sup_eq_left.2 (show is_admissible_matrix.bounded_doubled_coordinates g ⊥ ≤ is_admissible_matrix.subobject_of_weighted_submodule T from LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, (rfl : S = 0), rfl⟩; simp))]
  exact (LieSubalgebra.mem_normalizer_iff _ _).2 fun B n => b A m B (((l.module_condition_1 g r).2.2 T p.1).2.1 𝔥 a.2.2 n)
theorem normalizer_sup_subset (l : is_admissible_matrix.ComplexMatrixIdentities) {𝔲 : is_admissible_matrix.Sub r} (hu : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {p T : WittCoordinateLift (g + r)} (pm : p ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (CompatibleLevelOperators : T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) p)
    {𝔥 : SiegelGeometry.Lie (g + r)} (a1 : is_admissible_matrix.SmallRangeSequence 𝔥 T) (a2 : 𝔥 ≤ arithmetic_lie_lift ⊥ T) :
    is_admissible_matrix.SmallRangeSequence (is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ⊔ 𝔥) T ∧ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ⊔ 𝔥) T = is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.witt_lie_lift 𝔲 p) p := by
  have le : is_admissible_matrix.bounded_doubled_coordinates g ⊥ ≤ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 := LieSubalgebra.lieSpan_mono fun _ ⟨S, x, e⟩ => ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, -⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.analytic_sequence_of_orthogonal_splitting l hu (a1.exists_spanning_field_generators l) ((is_admissible_matrix.auxiliary_set_mono a2 T).trans ((is_admissible_matrix.galois_equivariant_correspondence_growth.analytic_sequence_witt_lift l is_admissible_matrix.galois_equivariant_correspondence_growth.orthogonal_splitting_bot CompatibleLevelOperators.1).trans
    (is_admissible_matrix.auxiliary_set_mono (sup_le_sup_left le _) T)))
  rw [← is_admissible_matrix.galois_equivariant_correspondence_growth.analytic_sequence_witt_lift_prime l hu pm CompatibleLevelOperators]
  exact ⟨a1.up le_sup_right u1.2.1, mem_subfield_of_algebraic_sequence.antisymm (is_admissible_matrix.auxiliary_set_mono (sup_le ((((l.module_condition_1 g r).2.2 T CompatibleLevelOperators.1).2.1 𝔥 a1.2.2).trans le_sup_right)
    le_sup_left) T)⟩

theorem homogeneous_elimination_comp {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : HomogeneousEliminationData a a') (h' : HomogeneousEliminationData b b') :
    HomogeneousEliminationData (fun i : κ × κ' => a i.1 * b i.2) fun i => a' i.1 * b' i.2 := by
  obtain ⟨⟨s, s0, rfl⟩, t, t0, rfl⟩ := And.intro h h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem homogeneous_elimination_prod_1 (σ : ℂ ≃+* ℂ) {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : HomogeneousEliminationData (fun i => σ (a i)) a') (h' : HomogeneousEliminationData (fun i => σ (b i)) b') :
    HomogeneousEliminationData (fun i : κ × κ' => σ (a i.1 * b i.2)) fun i => a' i.1 * b' i.2 := by simpa only [map_mul] using homogeneous_elimination_comp h h'
theorem coordinate_estimates_pair {a : κ → ℂ} {b : κ' → ℂ} (h : a ≠ 0) (h' : b ≠ 0) {P : ℂ → Prop}
    (u : ∀ i, P (definable_coordinate_bounds (fun i : κ × κ' => a i.1 * b i.2) i)) : (∀ i, P (definable_coordinate_bounds a i)) ∧ ∀ i, P (definable_coordinate_bounds b i) := by
  obtain ⟨⟨s, s0⟩, t, t0⟩ := And.intro (Function.ne_iff.1 h) (Function.ne_iff.1 h')
  exact ⟨fun i => (mul_div_mul_right _ _ t0).subst (u ((i.1, t), (i.2, t))), fun i => (mul_div_mul_left _ _ s0).subst (u ((s, i.1), (s, i.2)))⟩
theorem coordinate_condition_reindex_1 {ξ coordinate_values : κ → ℂ} {O : ValuationSubring ℂ} (h : matrix_subspace_map_condition ξ coordinate_values O) (e : κ' → κ) : matrix_subspace_map_condition (ξ ∘ e) (coordinate_values ∘ e) O := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨σ, s, rfl⟩
theorem matrix_subspace_map_of_coordinates {ξ coordinate_values : κ → ℂ} {O : ValuationSubring ℂ} (h : matrix_subspace_map_condition ξ coordinate_values O) : matrix_subspace_map_condition coordinate_values ξ O := by
  obtain ⟨σ, s, rfl⟩ := h
  refine ⟨σ.symm, fun a al m => ?_, funext fun i => (σ.symm_apply_apply _).symm⟩
  have h_loc_18757 := SiegelGeometry.ArithmeticMatrixTheory.equivariant_orbit_linear_map (σ.symm : ℂ →+* ℂ) al
  obtain ⟨b, rfl⟩ := σ.surjective a
  rw [RingHom.coe_coe, σ.symm_apply_apply] at h_loc_18757
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine s b h_loc_18757 (by_contra fun n => ?_)
  have u := not_le.1 (mt (O.valuation_le_one_iff b).1 n)
  have v : O.valuation b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u
  have w := O.valuation.map_add_lt (s _ h_loc_18757.inv ((O.valuation_le_one_iff _).1 v.le)) v
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 fun e : b = 0 => n (e ▸ zero_mem O))))] at w
  exact w.not_ge ((O.valuation_le_one_iff _).2 m)
theorem conjugate_field_condition (σ : ℂ ≃+* ℂ) {K k k₃ : Equ_100} [NumberField k] {ξ : κ → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ))
    (h1 : ∀ a ∈ K, σ a ∈ k₃) (h2 : ∀ i, σ (ξ i) ∈ k₃) : ∃ (k' : Equ_100) (_ : NumberField k') (_ : NumberField (k ⊔ k' : Equ_100)),
      field_height_constant k' = field_height_constant k ∧ (finrank ℚ (k ⊔ k' : Equ_100) : ℝ) ≤ finrank ℚ k ^ 2 ∧ (∀ a ∈ k, σ a ∈ k') ∧ k' ≤ k₃ := by
  have e := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  haveI := e.toLinearEquiv.finiteDimensional
  haveI : NumberField (k.map (σ : ℂ →+* ℂ).toRatAlgHom) := {}
  refine ⟨_, this, {}, by rw [field_height_constant, field_height_constant, NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq], ?_,
    fun a m => ⟨a, m, rfl⟩, IntermediateField.map_le_iff_le_comap.2 (hk.trans_le (sup_le h1
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h2))))⟩
  exact_mod_cast (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.toLinearEquiv.finrank_eq, sq])
theorem degree_bound_of_coordinates_mem (k : Equ_100) [NumberField k] {x : κ → ℂ} (h : ∀ i, definable_coordinate_bounds x i ∈ k) : SiegelGeometry.F.complex_polynomial_ideal_degree_condition ⊥ (finrank ℚ k) x := by
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun a => bot_le (a := k.toSubfield) a.2
  haveI : FiniteDimensional ℚ L := (inferInstance : FiniteDimensional ℚ k)
  exact ⟨L, Module.Finite.of_restrictScalars_finite ℚ _ _, Nat.le_of_dvd Module.finrank_pos
    (Dvd.intro_left _ (Module.finrank_mul_finrank ℚ (⊥ : Subfield ℂ) L)), fun i j => h (j, i)⟩

theorem exists_weighted_homogeneous_polynomial [Fintype κ] [Fintype κ'] {μ : Type} {P : MvPolynomial (κ × κ') ℂ} {d : ℕ} (h : P.IsHomogeneous d) (ι : P.support → μ)
    (c : κ') : ∃ F : MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) d ∧
      ∀ (a : μ → ℂ) x y, (∀ m, a (ι m) = P.coeff m) →
        aeval (Sum.elim (Sum.elim a (definable_coordinate_bounds y)) x) F = (y c)⁻¹ ^ d * eval (fun i => x i.1 * y i.2) P := by
  refine ⟨∑ m, X (.inl (.inl (ι m))) * ∏ e, (X (.inr e.1) * X (.inl (.inr (e.2, c)))) ^ m.1 e,
    IsWeightedHomogeneous.sum _ _ _ fun m _ => ?_, fun a x y e => ?_⟩
  · rw [← h (mem_support_iff.1 m.2), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
    exact (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun e _ =>
      ((isWeightedHomogeneous_X ℤ _ (Sum.inr e.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl (Sum.inr (e.2, c))))).pow (m.1 e))
  · rw [← is_admissible_matrix.homogeneous_ideal_vanishes_smul h, eval_eq', ← Finset.sum_coe_sort P.support]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, e, definable_coordinate_bounds, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul, mul_left_comm (x _)]
theorem exi_113 [Fintype κ] [Fintype κ'] {A A' : Type} {X : Set A} {X' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {K : Equ_100} {V}
    (h : SiegelGeometry.F.Closed_1 (X ×ˢ X') (complex_point_set (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) V) : ∃ (μ : Type) (_ : Fintype μ)
    (a : μ → K) (𝒢 : Finset (MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ)),
      (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) ∧ ∀ y ∈ X', θ' y ≠ 0 →
      {T | (T, y) ∈ V} = {T ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim (Sum.elim (fun i => (a i : ℂ)) (definable_coordinate_bounds (θ' y))) (θ T)) F = 0} := by
  classical
  obtain ⟨𝒯, h_arg_3353, rfl⟩ := h
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (κ × κ') ℂ) {P : MvPolynomial (κ × κ') ℂ |
    (∃ k, P.IsHomogeneous k) ∧ (∀ m, P.coeff m ∈ K) ∧ (fun x : A × A' => eval (fun i => θ x.1 i.1 * θ' x.2 i.2) P) ∈ 𝒯}).1
      (IsNoetherian.noetherian _)
  choose d hd using fun P : s => (s1 P.2).1
  choose F f1 f2 using fun p : s × κ' => exists_weighted_homogeneous_polynomial (μ := Σ P : s, P.1.support) (hd p.1) (fun m => ⟨p.1, m⟩) p.2
  refine ⟨Σ P : s, P.1.support, inferInstance, fun i => ⟨_, (s1 i.1.2).2.1 i.2⟩, Finset.univ.image F,
    Finset.forall_mem_image.2 fun p _ => ⟨_, f1 p⟩, fun y m n => Set.ext fun T => and_congr (and_iff_left m)
      ⟨fun u => Finset.forall_mem_image.2 fun p _ => (f2 p _ _ _ fun _ => rfl).trans (mul_eq_zero_of_right _ (u _ (s1 p.1.2).2.2)),
        fun u f hf => ?_⟩⟩
  obtain ⟨k, P, p1, p2, rfl⟩ := h_arg_3353 hf
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  have : Submodule.span _ ↑s ≤ RingHom.ker (eval fun i : κ × κ' => θ T i.1 * θ' y i.2) := Submodule.span_le.2 fun Q q =>
    (mul_eq_zero.1 ((f2 (⟨Q, q⟩, c) _ _ _ fun _ => rfl).symm.trans (u _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).resolve_left
      (pow_ne_zero _ (inv_ne_zero hc))
  exact this (s2.le (Submodule.subset_span ⟨⟨k, p1⟩, p2, hf⟩))

theorem integral_coordinate_specialization {A : Type} {θ : A → κ → ℂ} {P J : A → Prop} {C X : ℝ} {c : ℕ} (log_product_ratio_le_matrix_bound : 2 ≤ X) (h : ∀ F : Finset A, (∀ p ∈ F, P p) →
    (∀ p ∈ F, ∀ q ∈ F, HomogeneousEliminationData (θ p) (θ q) → p = q) → C * ((X ^ 2) ^ c) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < F.card → ∃ p ∈ F, J p)
    (S : Finset (κ × κ → ℂ)) (hS : ∀ a ∈ S, ∃ p, P p ∧ ¬ J p ∧ definable_coordinate_bounds (θ p) = a) : (S.card : ℝ) ≤ |C| * X := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, a1⟩
  · simpa using mul_nonneg (abs_nonneg C) (zero_le_two.trans log_product_ratio_le_matrix_bound)
  haveI : Nonempty A := ⟨(hS a₀ a1).choose⟩
  choose! f pair_eq_code_of_equality f1 f2 using hS
  have := mt (h (S.image f) (Finset.forall_mem_image.2 pair_eq_code_of_equality) (Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2
    fun a' ha' e => by rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', coordinate_estimate_eq e]])) fun ⟨_, h, jp⟩ =>
      (Finset.mem_image.1 h).elim fun a u => f1 a u.1 (u.2 ▸ jp)
  rw [Finset.card_image_of_injOn fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha'], not_lt] at this
  refine this.trans (mul_le_mul (le_abs_self C) ((Real.rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by nlinarith) (Nat.le_succ c)) (by positivity)).trans_eq ?_) (by positivity) (abs_nonneg C))
  rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]

theorem sum_height_le {h h' R β U P : ℝ} (h0 : 0 ≤ h') (local_pair_relation : 0 ≤ R) (h_ne_zero_720 : 0 ≤ β) (threshold_subspace_1 : 0 ≤ U) (scaled_corrections_mem_valuation_subring : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (spe_100 : h ≤ P * (R + P * β + U + P * h')) : h ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u scaled_corrections_mem_valuation_subring
  have scaled_det_eq_of_mem_span : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U threshold_subspace_1]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (scaled_det_eq_of_mem_span (by linarith))
  have a3 := spe_100.trans (scaled_det_eq_of_mem_span (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [scaled_det_eq_of_mem_span a2, scaled_det_eq_of_mem_span s0, scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span s0)]))
  linarith [scaled_det_eq_of_mem_span s0, scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span s0), scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span s0))]
theorem exists_exponential_counting_parameters {h h' hM R s σ δ n C analytic_matrix_condition_17 nat_matrix_cast extension_set_of_finset continuous_dbar_norm_sq_sum coeff_add_2 height_one_prime_weight lL W P Y Z : ℝ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h2 : 0 ≤ hM) (local_pair_relation : 0 ≤ R) (n0 : 0 ≤ n)
    (h_le_8259 : 1 ≤ δ) (analytic_at_of_local_condition : 0 ≤ height_one_prime_weight) (l1 : 0 ≤ lL) (a0 : 0 ≤ coeff_add_2) (pol_105 : 0 ≤ Y) (h_arg_2203 : s ≤ δ) (polynomial_identity_property_1 : δ ^ 2 ≤ Z) (ZY : δ * Y ≤ W * Z)
    (hP : P = 1 + |analytic_matrix_condition_17| + |nat_matrix_cast| + |extension_set_of_finset| + n ^ 3 * (1 + 4 * |C|) + n) (hσ : σ ≤ (1 + 4 * |C|) / (14 * P ^ 4))
    (e1 : R ≤ continuous_dbar_norm_sq_sum * δ ^ 2 + (s * height_one_prime_weight + n ^ 3 * ((h + h' + R) * σ + s * (lL + Y))))
    (e2 : h' ≤ nat_matrix_cast * (R + ((h + h' + R) / (14 * P ^ 4) + Y) + δ ^ 2)) (finite_prime_condition_of_max_valuation_diff : hM ≤ extension_set_of_finset * (h' + 1))
    (spe_100 : h ≤ analytic_matrix_condition_17 * (R + n * ((h + h' + R) / (14 * P ^ 4) + Y) + δ + (coeff_add_2 + hM))) :
    n * δ + h + 2 ≤ (n + 14 * P ^ 4 * (|continuous_dbar_norm_sq_sum| + height_one_prime_weight + n ^ 3 * (lL + W) + (n + 1) * W + 1 + coeff_add_2 + |extension_set_of_finset|) + 2) * Z := by
  have evr_100 := abs_nonneg analytic_matrix_condition_17
  have blm_100 := abs_nonneg nat_matrix_cast
  have def_100 := abs_nonneg extension_set_of_finset
  have par_102 : 0 ≤ n ^ 3 * (1 + 4 * |C|) := by positivity
  have scaled_corrections_mem_valuation_subring : 1 ≤ P := by linarith
  have rational_matrix_subspace_power_bounds : δ ≤ Z := by nlinarith
  have h_ne_zero_720 : 0 ≤ (h + h' + R) / (14 * P ^ 4) := by positivity
  have a1 := mul_le_mul (le_abs_self continuous_dbar_norm_sq_sum) polynomial_identity_property_1 (by positivity) (abs_nonneg _)
  have a2 := mul_le_mul_of_nonneg_right (h_arg_2203.trans rational_matrix_subspace_power_bounds) analytic_at_of_local_condition
  have a3 := mul_le_mul_of_nonneg_left hσ (show 0 ≤ n ^ 3 * (h + h' + R) by positivity)
  have le_one_sub_inv_mul : n ^ 3 * (s * (lL + Y)) ≤ n ^ 3 * ((lL + W) * Z) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have iterate_two_pow_le_ack : Y ≤ W * Z := (le_mul_of_one_le_left pol_105 h_le_8259).trans ZY
  have iterate_ack_le_higher_ack := mul_le_mul_of_nonneg_left iterate_two_pow_le_ack n0
  have a7 := finite_prime_condition_of_max_valuation_diff.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have u : ∀ x, 0 ≤ x → x ≤ x * Z := fun x u => le_mul_of_one_le_right u (by linarith)
  have iterate_ack_six_le_ack_eight : 0 ≤ n ^ 3 * ((lL + W) * Z) := mul_nonneg (by positivity) (by nlinarith)
  rw [show n ^ 3 * (h + h' + R) * ((1 + 4 * |C|) / (14 * P ^ 4)) = n ^ 3 * (1 + 4 * |C|) * ((h + h' + R) / (14 * P ^ 4)) by ring] at a3
  have e := mul_div_cancel₀ (h + h' + R) (show 14 * P ^ 4 ≠ 0 by positivity)
  generalize (h + h' + R) / (14 * P ^ 4) = β at *
  have c1 := mul_le_mul_of_nonneg_right (show n ^ 3 * (1 + 4 * |C|) ≤ P by linarith) h_ne_zero_720
  have c2 := mul_le_mul_of_nonneg_right (show n ≤ P by linarith) h_ne_zero_720
  have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul_of_nonneg_right (show |extension_set_of_finset| ≤ P by linarith) h1
  have integer_ring_criterion_of_saturation := mul_nonneg n0 pol_105
  have curve_point_bound_of_auxiliary_bounds := u _ (abs_nonneg continuous_dbar_norm_sq_sum)
  have valuation_extension_of_approximation := abs_nonneg continuous_dbar_norm_sq_sum
  have := sum_height_le (U := (|continuous_dbar_norm_sq_sum| + height_one_prime_weight + n ^ 3 * (lL + W) + (n + 1) * W + 1 + coeff_add_2 + |extension_set_of_finset|) * Z) h1 local_pair_relation h_ne_zero_720
    (by linarith [u _ analytic_at_of_local_condition, u _ a0, u _ def_100]) scaled_corrections_mem_valuation_subring e (by linarith [u _ a0, u _ def_100])
    (e2.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ analytic_at_of_local_condition, u _ a0, u _ def_100]) (by positivity) (by linarith)))
    (spe_100.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ analytic_at_of_local_condition, u _ a0, u _ def_100]) (by positivity) (by linarith)))
  linarith [mul_le_mul_of_nonneg_left rational_matrix_subspace_power_bounds n0]
end ArithmeticMatrix.ConjugateIntegralOrder
