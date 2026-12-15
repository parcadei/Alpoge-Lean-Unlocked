import P.ExistsBoundedCounterexampleCondition_M27722
import P.ExistsFractionOfAdjoinEq_M67010
import P.DifferentialHeightData_M07810

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Complex Filter Topology finite_scale_index.L
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)
open valuation_polynomial_data_1 (Alg_100)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n : ℕ} (c : WeightedAutomorphyFactor μ n) {y : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M}

theorem encoded_predicate_apply (α : transform_compatible D.n ℚ) : (exists_positive_trace_ratio α).map ofReal = intermediate_field_of_polynomial_hypotheses α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem bounded_relation_complexity_of_section_coordinate (h : D.OrderedFamilyIso D α) : analytic_on_complex_ball.differential_height_family_condition D (exists_positive_trace_ratio α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (bijective_mul_vec_and_image_cover h).1.1), hom_intertwines_ad h.2.2⟩, h.2.2.2⟩
theorem product_automorphism_of_family_iso (h : D.OrderedFamilyIso D α) : N.ProductFieldAutomorphism D (intermediate_field_of_polynomial_hypotheses α) := encoded_predicate_apply α ▸ fib_100.Ab.product_automorphism_of_real (bounded_relation_complexity_of_section_coordinate h).1
def conjugate_derivation_1 (π : μ.M ≃ₐ[ℂ] μ.M) (d : Derivation ℂ μ.M μ.M) : Derivation ℂ μ.M μ.M :=
  .mk' (π.toLinearMap ∘ₗ d.toLinearMap ∘ₗ π.symm.toLinearMap) fun a b => by simp
theorem transport_derivation_apply_2 (d : Derivation ℂ μ.M μ.M) (a : μ.M) : conjugate_derivation_1 π d (π a) = π (d a) := congrArg (fun z => π (d z)) (π.symm_apply_apply a)
def pull (u : IsUnit (intermediate_field_of_polynomial_hypotheses α).det) (p : μ.ring_lift_compatible α π) : WeightedAutomorphyFactor μ n where
  t b := π (c.t b)
  δ b := conjugate_derivation_1 π (c.δ b)
  dt i j := by rw [transport_derivation_apply_2, c.dt]; split_ifs <;> simp
  ch x := π.surjective.forall.2 fun a => by simp only [(p _).1, transport_derivation_apply_2, c.ch _ a, map_sum, map_mul]
  sp b := by
    have e : ∀ a, conjugate_derivation_1 π (c.δ b) a = ∑ q, π (c.δ b (μ.v q)) * μ.ξ ((intermediate_field_of_polynomial_hypotheses α)⁻¹ *ᵥ K.Bᵀ q) a := π.surjective.forall.2 fun a => by
      simp only [transport_derivation_apply_2, (p _).1, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, c.sp b a, map_sum, map_mul]
    intro a
    simp only [e, fun q => μ.ch ((intermediate_field_of_polynomial_hypotheses α)⁻¹ *ᵥ K.Bᵀ q) a, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
theorem mapped_row_mul_matrix (u : IsUnit (intermediate_field_of_polynomial_hypotheses α).det) (p : μ.ring_lift_compatible α π) (w : List (Fin n)) (b : Fin n) :
    (pull c u p).row w b = (π ∘ c.row w b) ᵥ* (intermediate_field_of_polynomial_hypotheses α).map (algebraMap ℂ μ.M) := funext fun k => by
  have e : ∀ a, w.foldr ((pull c u p).δ · ·) (π a) = π (w.foldr (c.δ · ·) a) := fun a => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih]; exact transport_derivation_apply_2 _ _
  refine (congrArg (w.foldr ((pull c u p).δ · ·)) ((p _).1 _)).trans ((e _).trans ?_)
  rw [← coefficient_linear_combination, mulVec_single_one, dotProduct, map_sum]
  exact sum_congr rfl fun i _ => by simp
theorem equivariant_domain_pullback (u : IsUnit (intermediate_field_of_polynomial_hypotheses α).det) (p : μ.ring_lift_compatible α π) (hy : y ∈ D.X) (r : c.EquivariantDomainMap (exists_positive_trace_ratio α *ᵥ y)) : (pull c u p).EquivariantDomainMap y :=
  ⟨hy, fun b => ⟨((p _).2 y hy).1.2 (r.2 b).1, π.surjective.forall.2 fun a m =>
    (congrArg (· ∈ _) (transport_derivation_apply_2 _ a)).mpr (((p _).2 y hy).1.2 ((r.2 b).2 a (((p _).2 y hy).1.1 m)))⟩⟩
theorem two_sided_phase_product_identity {F : Type} [CommRing F] (B : Subring F) {J : transform_compatible n F} (h : ∀ i j, J i j ∈ B) : J.det ∈ B := by
  rw [det_apply']
  exact B.sum_mem fun σ _ => B.mul_mem (intCast_mem B _) (B.prod_mem fun i _ => h _ _)
theorem inv_mem' {F : Type} [Field F] (B : Subring F) {J S : transform_compatible n F} (e : J * S = 1) (h : ∀ i j, J i j ∈ B) (d : J.det⁻¹ ∈ B)
    (i j : Fin n) : S i j ∈ B := by
  rw [← inv_eq_right_inv e, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine B.mul_mem d (two_sided_phase_product_identity B fun p q => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [B.one_mem, B.zero_mem, h p q]
theorem transition_matrices_mul_eq_one (c' : WeightedAutomorphyFactor μ n) : (of fun b u => c.δ u (c'.t b)) * (of fun u j => c'.δ j (c.t u)) = 1 := Matrix.ext fun b j => by
  rw [one_apply, mul_apply, ← ite_cond_congr (propext eq_comm), ← c'.dt, coordinate_change_expansion c c']
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem exists_additive_map_algebraic_kernel : ∃ l : ℂ →+ ℂ, (∀ z, l z = 0 ↔ IsAlgebraic ℚ z) ∧ ∀ a z, IsAlgebraic ℚ a → l (a * z) = a * l z := by
  obtain ⟨q, h⟩ := (LinearMap.range (Algebra.linearMap Alg_100 ℂ)).exists_isCompl
  exact ⟨q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm, fun z => (Submodule.coe_eq_zero.trans
    (Submodule.linearProjOfIsCompl_apply_eq_zero_iff h.symm)).trans ⟨by rintro ⟨a, rfl⟩; exact mem_algebraicClosure_iff.1 a.2,
      fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩⟩, fun a z m =>
    map_smul (q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm) (⟨a, mem_algebraicClosure_iff.2 m⟩ : Alg_100) z⟩
variable {c} in
theorem exists_theta_mem_mul_with_smul_identity (r : c.EquivariantDomainMap y) : (of fun b => μ.val y ∘ c.row [] b) * (K.B * of fun p a => μ.val y (c.δ a (μ.v p))) = 1 := by
  ext b a
  have := (IntegralMatrixHypotheses.pol_100 r.1 (fun p => IntegralMatrixHypotheses.mul r.1 ⟨(r.2 a).2 _ ((μ.hom y r.1).2.1 p).1, rfl⟩ (integral_matrix_fold r [] b (K.Bᵀ p))) univ).2
  simp only [List.foldr_nil, ← c.sp, c.dt] at this
  rw [← Matrix.mul_assoc, mul_apply, one_apply]
  refine ((sum_congr rfl fun p _ => mul_comm _ _).trans this.symm).trans ?_
  rcases eq_or_ne a b with rfl | e
  · simp [(IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer r.1).2]
  · simp [e, e.symm, (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1).2]

theorem integrality_of_local_decomposition (cn : absolute_value_bound_statement) (tendsto_diagonal_of_uniform : dedekind_ideal_property) (el : analytic_matrix_data.orthogonal_splitting_polynomial_estimate) : derivation_stable_subring_condition := fun D K μ n c y B cm r hB hπ => by
  obtain ⟨l, analytic_at_of_local_condition, l1⟩ := exists_additive_map_algebraic_kernel
  have hy := r.1
  have on := exists_theta_mem_mul_with_smul_identity r
  generalize K.B * (of fun p a => μ.val y (c.δ a (μ.v p))) = X₀ at on
  obtain ⟨R, hR⟩ : ∃ R : List (Fin n) → Matrix (Fin n) (Fin D.n) ℂ, R = fun w => of fun b => μ.val y ∘ c.row w b := ⟨_, rfl⟩
  have com_109 : ∀ x, R [] *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := fun x => Iff.trans ⟨fun e w b p => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 p)]; exact congrFun (hR ▸ e :) b, fun e => hR ▸ funext fun b => e [] b le_rfl⟩
    (((tendsto_diagonal_of_uniform D K μ n c).2 y r).1 x).1
  have e0 : R [] * (D.pm y * X₀) = 1 := by
    rw [← Matrix.mul_assoc, show R [] * D.pm y = R [] from ext_iff_mulVec.2 fun x => by
      rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_sub, com_109, mulVec_sub, fib_100.Ab.projection_mul_vec_idempotent hy, sub_self], hR, on]
  have e1 : D.pm y * X₀ * R [] = D.pm y := ext_iff_mulVec.2 fun x => by
    rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub, ← com_109, mulVec_sub, mulVec_mulVec, hR, on, one_mulVec, sub_self]
  have e2 : D.complex_structure_intertwine y * (D.pm y * X₀) = -I • (D.pm y * X₀) := ext_iff_mulVec.2 fun x => by
    simp only [smul_mulVec, ← mulVec_mulVec, holds_after_finite_extension.NaturalScalarFamilyCondition.complex_structure_negative_projection (holds_after_finite_extension.NaturalScalarFamilyCondition.mem_homogeneous_system_of_mem_domain hy)]
  generalize D.pm y * X₀ = Ξ at e0 e1 e2
  suffices ∀ k (w : Fin k → Fin n), (R (List.ofFn w) * Ξ).map l = 0 from ⟨Ξ, _, e1, fun w b a => (analytic_at_of_local_condition _).1 (by
    have := congrFun (congrFun (this _ w.get) b) a
    rwa [List.ofFn_get, hR] at this)⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | com_109
  · exact fun w => by rw [List.ofFn_zero, e0]; ext b a; exact (analytic_at_of_local_condition _).2 (by rw [one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])
  obtain ⟨Z, int_109⟩ : ∃ Z : (Fin k → Fin n) → transform_compatible n ℂ, Z = fun w => (R (List.ofFn w) * Ξ).map l := ⟨_, rfl⟩
  let T := fun g : transform_compatible D.n ℝ => R [] * (g.map ofReal * Ξ)
  let S := fun g : transform_compatible D.n ℝ => R [] * ((scaled_mul_mem_filtration D.L ℂ)⁻¹ * ((g.map ofReal)ᵀ * scaled_mul_mem_filtration D.L ℂ) * Ξ)
  have cr : Continuous fun g : transform_compatible D.n ℝ => g.map ofReal := continuous_id.matrix_map continuous_ofReal
  have eq_zero_of_forall_lie_eq_zero : Continuous T := continuous_const.matrix_mul (cr.matrix_mul continuous_const)
  have cS : Continuous S := continuous_const.matrix_mul ((continuous_const.matrix_mul (cr.matrix_transpose.matrix_mul
    continuous_const)).matrix_mul continuous_const)
  intro w
  obtain ⟨g1, g2⟩ := closure_minimal (t := {g | S g * T g = 1} ∩ {g | Z w * T g = ∑ u, (∏ j, S g (u j) (w j)) • (T g * Z u)})
    (by
      rintro _ ⟨α, ⟨-, -, ⟨a, -⟩, f, -⟩, rfl⟩
      obtain ⟨π, p, m⟩ := hπ α a f
      have u := product_automorphism_of_family_iso a
      have t : intermediate_field_of_polynomial_hypotheses α * Ξ = Ξ * T (exists_positive_trace_ratio α) := by
        rw [← Matrix.mul_assoc Ξ, e1, ← Matrix.mul_assoc, ← f, ← fib_100.Ab.automorphism_intertwines_projection (bounded_relation_complexity_of_section_coordinate a).1, ← e1, encoded_predicate_apply, Matrix.mul_assoc,
          Matrix.mul_assoc, e0, Matrix.mul_one]
      have st : S (exists_positive_trace_ratio α) * T (exists_positive_trace_ratio α) = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc _ (intermediate_field_of_polynomial_hypotheses α), encoded_predicate_apply, mul_assoc,
          SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration u.2 (mul_nonsing_inv _ u.1), nonsing_inv_mul _ analytic_on_complex_ball.P.det_is_unit_1, Matrix.one_mul, e0]
      have r' := equivariant_domain_pullback c u.1 p hy (f.symm ▸ r)
      have v : ∀ w b, (μ.val y ∘ (pull c u.1 p).row w b) ᵥ* Ξ = (R w * Ξ * T (exists_positive_trace_ratio α)) b := fun w b => by
        rw [Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, mapped_row_mul_matrix, hR]
        refine congrArg (· ᵥ* Ξ) (funext fun k => (IntegralMatrixHypotheses.pol_100 hy (fun i => IntegralMatrixHypotheses.mul hy (a := π (c.row w b i))
          (z := μ.val y (c.row w b i)) ?_ (IntegralMatrixHypotheses.const hy (intermediate_field_of_polynomial_hypotheses α i k))) univ).2)
        have := ((p _).2 y hy).1.2 (f.symm ▸ matrix_action_apply_mem r w b i)
        exact ⟨this, (((p _).2 y hy).2 this).trans (congrArg (μ.val · _) f)⟩
      replace m : ∀ b, (pull c u.1 p).t b ∈ B := m
      generalize pull c u.1 p = c' at r' v m
      have j := transition_matrices_mul_eq_one c c'
      have derivation_coordinate_eq_sum := fun b u => (hB _ (m b)).2.2.2 u
      have d := two_sided_phase_product_identity B (J := of fun b u => c.δ u (c'.t b)) derivation_coordinate_eq_sum
      have deriv_eq_sub_base_value := inv_mem' B j derivation_coordinate_eq_sum ((hB _ d).2.2.1 (left_ne_zero_of_mul_eq_one ((IntegralMatrixHypotheses.mul hy ⟨(hB _ d).1, rfl⟩ ⟨two_sided_phase_product_identity (μ.O y).toSubring
        (J := of fun u j => c'.δ j (c.t u)) fun u j => (r'.2 j).2 _ (r.2 u).1, rfl⟩).2.symm.trans (by
          rw [← det_mul, j, det_one]; exact (IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer hy).2))))
      have dot : ∀ {s : complex_coordinate_condition D.n μ.M} (a), (∀ i, s i ∈ μ.O y) → IntegralMatrixHypotheses μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) (((μ.val y ∘ s) ᵥ* Ξ) a) :=
        fun a h => IntegralMatrixHypotheses.pol_100 hy (fun i => IntegralMatrixHypotheses.mul hy ⟨h i, rfl⟩ (IntegralMatrixHypotheses.const hy _)) univ
      have transformed_chart_value : ∀ u e a, IntegralMatrixHypotheses μ y (c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) ((R u * Ξ) e a) := fun u e a => hR ▸ dot a (matrix_action_apply_mem r u e)
      have h_loc_13373 : ∀ b a, IntegralMatrixHypotheses μ y (c.δ a (c'.t b)) (T (exists_positive_trace_ratio α) b a) := fun b a => ⟨(hB _ (derivation_coordinate_eq_sum b a)).1, by
        have := (IntegralMatrixHypotheses.pol_100 hy (fun e => (transformed_chart_value [] e a).mul hy ⟨(hB _ (derivation_coordinate_eq_sum b e)).1, rfl⟩) univ).2
        simp only [coefficient_linear_combination, List.foldr_nil, ← c.ch, e0, one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at this
        rw [← this, ← Matrix.one_mul (T _), ← e0, ← v, ← (dot a (matrix_action_apply_mem r' [] b)).2, coefficient_linear_combination, List.foldr_nil]⟩
      have vS : S (exists_positive_trace_ratio α) = of fun u j => μ.val y (c'.δ j (c.t u)) := left_inv_eq_right_inv st (Matrix.ext fun b a => by
        refine (IntegralMatrixHypotheses.pol_100 hy (fun u => (h_loc_13373 b u).mul hy ⟨(hB _ (deriv_eq_sub_base_value u a)).1, rfl⟩) univ).2.symm.trans
          ((congrArg _ (congrFun (congrFun j b) a)).trans ?_)
        rw [one_apply, one_apply]; split_ifs; exacts [(IntegralMatrixHypotheses.tendsto_of_flat_valuation_transfer hy).2, (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy).2])
      refine ⟨st, Matrix.ext fun b a => ?_⟩
      have sp : ∀ s ∈ Submodule.span B {s | ∃ u e, u.length < k ∧ s = c.row u e},
          ∃ z, IntegralMatrixHypotheses μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) z ∧ l z = 0 := fun s h => by
        induction h using Submodule.span_induction with
        | mem s h =>
          obtain ⟨u, e, h, rfl⟩ := h
          exact ⟨_, transformed_chart_value u e a, by simpa using congrFun (congrFun (ih _ h u.get) e) a⟩
        | zero => exact ⟨0, (congrArg (IntegralMatrixHypotheses μ y · _) (zero_dotProduct _)).mpr (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion hy), map_zero l⟩
        | add s s' _ _ h h' =>
          obtain ⟨z, h1, h2⟩ := h; obtain ⟨z', h3, h4⟩ := h'
          exact ⟨_, (congrArg (IntegralMatrixHypotheses μ y · _) (add_dotProduct s s' _)).mpr (h1.add hy h3), by rw [map_add, h2, h4, add_zero]⟩
        | smul x s _ h =>
          obtain ⟨z, h1, h2⟩ := h
          exact ⟨_, (congrArg (IntegralMatrixHypotheses μ y · _) (smul_dotProduct x.1 s _)).mpr (IntegralMatrixHypotheses.mul hy ⟨(hB _ x.2).1, rfl⟩ h1),
            by rw [l1 _ _ (hB _ x.2).2.1, h2, mul_zero]⟩
      obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := sp _ ((cn D K μ n c).2 n c' B (fun i => ⟨fun x h => (hB x h).2.2.2 i, fun j => ⟨derivation_coordinate_eq_sum j i, deriv_eq_sub_base_value i j⟩⟩) k w b)
      have pm := fun u : Fin k → Fin n => B.prod_mem (t := univ) fun j _ => deriv_eq_sub_base_value (u j) (w j)
      have unit_equation_ratio_height_le := (map_zeta_ratio_inv_action.add hy (IntegralMatrixHypotheses.pol_100 hy (fun u : Fin k → Fin n => IntegralMatrixHypotheses.pol_100 hy (fun e => ((IntegralMatrixHypotheses.witt_filtration_finset_prod hy (fun j =>
        ⟨(hB _ (deriv_eq_sub_base_value (u j) (w j))).1, rfl⟩) univ).mul hy (h_loc_13373 b e)).mul hy (transformed_chart_value (List.ofFn u) e a)) univ) univ)).2
      simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, of_apply, sub_add_cancel,
        (dot a (matrix_action_apply_mem r' _ b)).2, v] at unit_equation_ratio_height_le
      have image_mem_target := fun b a => (h_loc_13373 b a).2 ▸ (hB _ (derivation_coordinate_eq_sum b a)).2.1
      have relation_witness_weight := fun u : Fin k → Fin n => (IntegralMatrixHypotheses.witt_filtration_finset_prod hy (fun j => ⟨(hB _ (deriv_eq_sub_base_value (u j) (w j))).1, rfl⟩) univ).2 ▸ (hB _ (pm u)).2.1
      have := congrArg l unit_equation_ratio_height_le
      simp only [of_apply] at relation_witness_weight
      rw [mul_apply] at this
      simp only [map_add, determinant_product_equations_of_fintype, zero_add, map_sum, mul_comm _ (T (exists_positive_trace_ratio α) _ a), mul_assoc, l1 _ _ (image_mem_target _ _), l1 _ _ (relation_witness_weight _)] at this
      simp only [int_109, vS, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply (N := T _), mul_apply (M := T _), map_apply,
        of_apply, mul_sum, mul_comm _ (T (exists_positive_trace_ratio α) _ a)]
      exact this)
    ((isClosed_eq (cS.matrix_mul eq_zero_of_forall_lie_eq_zero) continuous_const).inter (isClosed_eq (continuous_const.matrix_mul eq_zero_of_forall_lie_eq_zero)
      (continuous_finset_sum _ fun u _ => (continuous_finset_prod _ fun j _ => cS.matrix_elem _ _).smul
        (eq_zero_of_forall_lie_eq_zero.matrix_mul continuous_const)))) (((el D).1 y cm).2.2 (Real.pi / k))
  have t : T (NormedSpace.exp (ad D.L ℝ ((Real.pi / k) • y))) = exp (-(Real.pi / k * I)) • 1 := by
    rw [← e0, ← Matrix.mul_smul]
    refine congrArg (R [] * ·) (ext_iff_mulVec.2 fun x : Fin n → ℂ => ?_)
    rw [← mulVec_mulVec, smul_mulVec]
    refine analytic_matrix_data.ProjectiveCoordinates.real_exp_mul_complex_eigenvector _ ?_
    rw [← ad_complexification, show block_mem_lie_algebra_iff ((Real.pi / k) • y) = (Real.pi / k : ℂ) • block_mem_lie_algebra_iff y from funext fun i => by simp [block_mem_lie_algebra_iff], ad_smul_of_comm_ring, smul_mulVec,
      mulVec_mulVec, show ad D.L ℂ (block_mem_lie_algebra_iff y) * Ξ = _ from e2, smul_mulVec, smul_smul, mul_neg]
  simp only [Set.mem_setOf_eq, t, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at g1 g2
  rw [(eq_inv_smul_iff₀ (exp_ne_zero _)).2 g1, sum_eq_single w (fun u _ e => by
    obtain ⟨j, e⟩ := Function.ne_iff.1 e
    rw [prod_eq_zero (mem_univ j) (by simp [e]), zero_smul]) (by simp), smul_comm] at g2
  have := smul_right_injective _ (exp_ne_zero _) g2
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin, ← exp_neg, neg_neg,
    ← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 com_109.ne' : (k : ℂ) ≠ 0), exp_pi_mul_I, neg_smul, one_smul] at this
  exact Matrix.ext fun b a => CharZero.eq_neg_self_iff.1 (congrFun (congrFun (int_109 ▸ this :) b) a)

theorem exists_coprime_multiplier (h : D.OrderedFamilyIso D α) : ∃ d, integral_matrix_polynomial_bound.WeightedPullbackData D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => (bounded_relation_complexity_of_section_coordinate h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _)))
  have i := mul_nonsing_inv α u
  have exi_145 : ∀ (A : transform_compatible D.n ℚ) (m : ℕ) i j, (((m * A.den : ℕ) : ℚ) * A i j).den = 1 := fun A m i j => by
    rw [← A.num_div_den i j, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 A.den_ne_zero)]
    exact_mod_cast Rat.den_intCast (m * A.num i j)
  refine ⟨α⁻¹.den * α.den, Nat.pos_of_ne_zero (mul_ne_zero α⁻¹.den_ne_zero α.den_ne_zero), h.2.2, α⁻¹, ⟨SurjectiveParabolicLieEndomorphism.exi_104 h.2.2.1 i,
    fun y hy => ?_⟩, nonsing_inv_mul α u, i, fun p q => ⟨exi_145 _ _ _ _, mul_comm α.den _ ▸ exi_145 _ _ _ _⟩⟩
  obtain ⟨x, m, rfl⟩ := (bijective_mul_vec_and_image_cover h).2 hy
  change exists_positive_trace_ratio α⁻¹ *ᵥ exists_positive_trace_ratio α *ᵥ x ∈ _
  rwa [mulVec_mulVec, ← matrix_transform_mul_1, nonsing_inv_mul α u, trace_ratio_one, one_mulVec]
theorem val_bot_of_val {T : valuation_polynomial_data_1.CompatibleLevelOperators} {A : Subgroup T.G} {x : T.X} {a : T.F} {z : ℂ} : Val A x a z → Val ⊥ x a z :=
  fun ⟨j, f, _, g, _, h⟩ => ⟨j, f, by rintro _ rfl; simp, g, by rintro _ rfl; simp, h⟩
variable {c} in
theorem eventually_equivariant_domain_map_1 (r : c.EquivariantDomainMap y) : ∀ᶠ x in 𝓝[D.X] y, c.EquivariantDomainMap x := by
  have e := fun a h => ((μ.hom y r.1).2.2.2 a h).2.2.1
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun b => e _ (r.2 b).1,
    eventually_all.2 fun b => eventually_all.2 fun p => e _ ((r.2 b).2 _ ((μ.hom y r.1).2.1 p).1)] with x m h h'
  exact ⟨m, fun b => ⟨h b, fun a o => c.sp b a ▸ sum_mem fun p _ => mul_mem (h' b p) (orbit_stable_under_action m o _)⟩⟩

theorem exists_intermediate_field_with_indep_generators (va : prime_field_principle) (tendsto_diagonal_of_uniform : dedekind_ideal_property) (eval_tensor_polynomial : derivation_stable_subring_condition) (pl : eq_zero_of_eventually_vec_mul_eq_zero) : theta_valuation_condition := fun T D o m K μ ψ n a c x L transcendence_basis_specialization_step hc weierstrass_invariants_and_torsion_mem affine_relation_system_and hL ι κ _ _ z f w b li e i => by
  have r := weierstrass_invariants_and_torsion_mem x affine_relation_system_and
  have definable_of_prime_presentations := fun i j => let ⟨_, h⟩ := (hL _).1 (f i j).2; ((transcendence_basis_specialization_step.val _ _ _).1 (val_bot_of_val h)).1
  have ev : ∀ y, c.EquivariantDomainMap y → (∀ i j, ψ (f i j) ∈ μ.O y) → ∀ i k, IntegralMatrixHypotheses μ y ((∑ j, ψ (f i j) • c.row (w j) (b j)) k)
      (∑ j, μ.val y (ψ (f i j)) * μ.val y (c.row (w j) (b j) k)) := fun y r h i k => by
    rw [Finset.sum_apply]; exact IntegralMatrixHypotheses.pol_100 r.1 (fun j => IntegralMatrixHypotheses.mul r.1 ⟨h i j, rfl⟩ ⟨matrix_action_apply_mem r _ _ k, rfl⟩) univ
  refine pl D K μ _ (fun v h => by simp [sum_dotProduct, (tendsto_diagonal_of_uniform D K μ n c).1 v h]) _ r.1 (fun k => (ev _ r definable_of_prime_presentations i k).1) ?_
  filter_upwards [eventually_equivariant_domain_map_1 r, eventually_all.2 fun i => eventually_all.2 fun j => ((μ.hom _ r.1).2.2.2 _ (definable_of_prime_presentations i j)).2.2.1]
    with y r h cm
  obtain ⟨x, rfl⟩ := o.im.1.ge r.1
  have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => transcendence_basis_specialization_step.cm x cm g _ ((transcendence_basis_specialization_step.val _ _ _).2 ⟨p, rfl⟩)
  obtain ⟨Ξ, G, g1, g2⟩ := eval_tensor_polynomial D K μ n c _ (ψ.range ⊓ (μ.O (o.pr x)).toSubring) cm r (by
    rintro _ ⟨⟨g, rfl⟩, p⟩
    exact ⟨p, al g p, fun s => ⟨⟨g⁻¹, map_inv₀ _ _⟩, ((μ.hom _ r.1).2.2.2 _ p).1 s⟩, fun i => ⟨⟨_, (hc i).2 g⟩, (r.2 i).2 _ p⟩⟩)
    fun α h s => by
      obtain ⟨g, rfl⟩ := (o.inj.2 α).2 (exists_coprime_multiplier h)
      obtain ⟨π, p, -⟩ := (va T).2.1 g
      obtain ⟨π', p1, p2⟩ := transcendence_basis_specialization_step.pull g π p
      exact ⟨π', p1, fun b => ⟨⟨_, (p2 _).trans (congrArg π' (hc b).1)⟩, ((p1 _).2 _ r.1).1.2 (s.symm ▸ (r.2 b).1)⟩⟩
  have q : ∀ i s, ((μ.val (o.pr x) ∘ ∑ j, ψ (f i j) • c.row (w j) (b j)) ᵥ* Ξ) s =
      ∑ j, μ.val (o.pr x) (ψ (f i j)) * ((μ.val (o.pr x) ∘ c.row (w j) (b j)) ᵥ* Ξ) s := fun i s => by
    simp only [vecMul, dotProduct, Function.comp_apply, (ev _ r h i _).2, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [← g1, ← vecMul_vecMul, show _ ᵥ* Ξ = 0 from funext fun s => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li
    (fun i => ⟨_, (congrArg (· ∈ Alg_100) (q i s)).mpr (sum_mem fun j _ => mul_mem (mem_algebraicClosure_iff.2 (al _ (h i j)))
      (mem_algebraicClosure_iff.2 (g2 _ _ s)))⟩) ?_ i), zero_vecMul]
  have t : ∀ k, ∑ i, z i * μ.val (o.pr x) ((∑ j, ψ (f i j) • c.row (w j) (b j)) k) = 0 := fun k =>
    (IntegralMatrixHypotheses.pol_100 r.1 (fun i => IntegralMatrixHypotheses.smul r.1 (z i) ⟨(ev _ r h i k).1, rfl⟩) univ).2.symm.trans
      ((congrArg _ ((Finset.sum_apply _ _ _).symm.trans (congrFun e k))).trans (IntegralMatrixHypotheses.exists_bounded_local_ideal_expansion r.1).2)
  refine (sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_sum _ _ _)).trans (sum_comm.trans (sum_eq_zero fun k _ => ?_))
  simp only [← mul_assoc, ← sum_mul, Function.comp_apply, t, zero_mul]

end finite_scale_index.valuation_matrix_subring.P
