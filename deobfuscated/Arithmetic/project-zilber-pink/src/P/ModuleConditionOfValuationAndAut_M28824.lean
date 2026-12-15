import P.LieWordBoundOfInjectiveSumElim_M17949

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField

theorem alg_hom_eq_of_separable_pow (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) : finite_equations_for_tangent_minor_image := by
  intro D C ζ z c₀
  have B := (C.base 3 three_pos dvd_rfl).1.model
  let φ : MvPolynomial (Option (Fin (C.r 3))) ℤ →+* MvPolynomial (Fin (C.r 3)) ℂ :=
    (aeval fun o => o.elim (MvPolynomial.C ζ) MvPolynomial.X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (Fin (C.r 3)) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (Fin (C.r 3)) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ D.X | C.θ 3 τ c₀ ≠ 0}, RingHom.ker ((eval (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ D.X, C.θ 3 τ c₀ ≠ 0 → eval (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun x off => ⟨fun hx => ?_, by rintro ⟨τ, a, b, rfl⟩ f c; exact (hE f).1 (Ideal.subset_span c) τ a b⟩⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ D.X, C.θ 3 τ c₀ ≠ 0 → eval (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have index_weight : ∀ c, MvPolynomial.X c ∈ φ.range := fun c => ⟨MvPolynomial.X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, MvPolynomial.C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap MvPolynomial.C)).2
    (Set.singleton_subset_iff.2 ⟨MvPolynomial.X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (index_weight c₀) (one_mem _)) fun τ _ b => by simp [exists_intermediate_field_with_indep_generators, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x (by rintro rfl; simp at one) off fun k P h y => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ D.X (C.θ 3) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v => by
          obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (lift_intertwining_and_commutation z (u ζ (Subfield.subset_closure rfl)))
          obtain ⟨p', w, a, b⟩ := e1 p v
          exact ⟨p', e2 _ _ _ a b⟩) k P h y)
    rintro Q ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩
    have mono : ∀ m, ∃ b ≠ 0, MvPolynomial.C b ∈ φ.range ∧ MvPolynomial.C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, wed_100, w⟩ := Subfield.mem_closure_iff.1 (definable_formula_exists_arrays m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v wed_100, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (index_weight i) _)
    obtain ⟨b, exi_122, -, evr_100⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, MvPolynomial.C b ∈ φ.range ∧ MvPolynomial.C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, exi_122, evr_100, blm_100⟩ =>
        ⟨a * b, mul_ne_zero a0 exi_122, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (MvPolynomial.C a) (MvPolynomial.C b), mul_assoc]
          exact ⟨mul_mem evr_100 a1, add_mem (mul_mem evr_100 a2) (mul_mem a1 blm_100)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at evr_100
    have := hx _ evr_100 fun τ a _ => by
      rw [map_mul, show exists_intermediate_field_with_indep_generators (C.θ 3) c₀ τ = (C.θ 3 τ c₀)⁻¹ • C.θ 3 τ from funext fun _ => div_eq_inv_mul _ _,
        SiegelGeometry.CompatibleRealComplexCoordinates.eval_smul_of_homogeneous bracket_quadratic_form_le, eva_104 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left exi_122
  replace one : s * C.θ 3 τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [exists_intermediate_field_with_indep_generators, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem auxiliary_height_estimate {X Y : ℕ} (h : 2 ≤ X) : Y + (X * Y + (Y + X * Y) + X * Y * Y) ≤ (X + Y) ^ 3 := by
  have a := Nat.mul_le_mul_right Y h
  have b := Nat.mul_le_mul_right (X * Y) h
  have e : (X + Y) ^ 3 = X ^ 3 + 3 * (X * (X * Y)) + 3 * (X * Y * Y) + Y ^ 3 := by ring
  omega
theorem module_condition_of_valuation_and_aut (uniform_points_of_local_bounds_2 : valuation_extension_condition_9) (aut : SiegelGeometry.F.zilber_pink_height_bound_13) : number_field_valuation_hypothesis_7 := fun D C ζ z m n _ => ⟨3, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G local_congruence_of_intertwining log_product_ratio_le_matrix_bound ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩, e⟩ := coordinate_derivative_of_simple_root ok
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := exists_monic_of_scaled_root p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast local_congruence_of_intertwining.le
    have polynomial_bound_by_sixth_power := auxiliary_height_estimate (Y := Y) log_product_ratio_le_matrix_bound
    refine ((box_parametrization_principle.valuation_absolute_value_estimate _ L T local_congruence_of_intertwining.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q bracket_quadratic_form_le eva_104 fun k h => ?_).mono (by omega) ?_
    · rw [definable_exists_finite_coefficient_data k h]
      refine ((finite_place_sum_of_projective_image local_congruence_of_intertwining (I.u j) (projection_eq_of_bracket_eq_zero k)).mul (((finite_place_sum.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (definable_formula_exists_arrays.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two polynomial_bound_by_sixth_power
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := local_congruence_of_intertwining.basis.isAlgebraic_field
  have extension_set_of_finset := lie_102 local_congruence_of_intertwining.basis
  have map_ring_bifiltration_exp_mul_exp := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (matrix_submodule T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (matrix_submodule T) := by
    rw [IntermediateField.adjoin_adjoin_left, PlaneCurveParametrizationData.K, ← Set.union_assoc]
  have deriv_adjoint_exponential : FiniteDimensional (matrix_submodule T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have transform_generated_degree : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := SiegelGeometry.MatrixSpecialization.exists_rank_bound_of_valuation_le (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.exists_ring_maps_with_nilpotent_images (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := SiegelGeometry.MatrixSpecialization.exists_complex_aut_between_embeddings_1 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using uniform_points_of_local_bounds_1 uniform_points_of_local_bounds_2 z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (matrix_submodule T) E K, (Module.finrank_mul_finrank (matrix_submodule T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul local_congruence_of_intertwining.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩

end finite_scale_index.H.U
