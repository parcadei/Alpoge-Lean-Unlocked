import P.AffineRelationSystem_M41489
import P.FgAdjoinAndIsTranscendenceBasis_M65629
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.P
end ValuedPolynomialAlgebra.P
namespace AlgebraicCoordinates.P
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.P
variable [lie_coordinate_transform]
open MvPolynomial hiding funext
open ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 Finset Matrix
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
variable {M κ δ k j G m g₁ g : ℕ} {U : ℝ} {D : OrthogonalMatrixSplitting M κ δ} {R : SplittingSizeWitness D k j G U} (Γ : PlaneCurveParametrizationData R m g₁ g)
abbrev uniform_lie_comparison := (Σ a : Fin 2, Fin (Γ.r a) × (Fin (M + 1) → Fin (Γ.E + 1 + a + 1))) ⊕ (Fin (M + 1) × Fin (Γ.r 0)) × Option (Fin (Γ.r 1)) ⊕
  Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
abbrev binary_lie_comparison_property := Option (Σ a, Fin m → Fin (Γ.r a))
abbrev is_projective_tensor_power := (Fin R.s ⊕ Fin m × Fin (M + 1)) ⊕ uniform_lie_comparison Γ ⊕ binary_lie_comparison_property Γ
abbrev FiniteRelationWitnesses := Fin (Γ.r 1) ⊕ Fin (M + 1) × Fin (Γ.r 0) ⊕ Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
section
variable {A B : Type} [CommRing A] [CommRing B] (u : is_projective_tensor_power Γ → A)
def analytic_ideal_condition_1 (a : Fin 2) (l : Fin (Γ.r a)) (i : Fin m) : A := finite_of_separating_valuations (fun μ => u (.inr (.inl (.inl ⟨a, l, μ⟩)))) fun l => u (.inl (.inr (i, l)))
def valuation_tuple_equivalent (a : Fin 2) (J : Fin m → Fin (Γ.r a)) : A := ∑ T, u (.inr (.inl (.inr (.inr ⟨a, J, T⟩)))) * ∏ i, analytic_ideal_condition_1 Γ u a (T i) i
def determinant_product_equations : Option (FiniteRelationWitnesses Γ) → A
  | none => (∏ w, u (.inr (.inl (.inr (.inl (w, none)))))) * ((∏ a, (of fun i l => analytic_ideal_condition_1 Γ u a l (Γ.em a i)).det *
      (of fun J J' => u (.inr (.inl (.inr (.inr ⟨a, J, J'⟩))))).det) * ∏ o, u (.inr (.inr o)))
  | some (.inl l) => analytic_ideal_condition_1 Γ u 1 l Γ.i₀ - u (.inl (.inr (Γ.i₀, (Γ.complexity_select_option l).1))) * analytic_ideal_condition_1 Γ u 0 (Γ.complexity_select_option l).2 Γ.i₀
  | some (.inr (.inl w)) => u (.inr (.inl (.inr (.inl (w, none))))) * (u (.inl (.inr (Γ.i₀, w.1))) * analytic_ideal_condition_1 Γ u 0 w.2 Γ.i₀) -
      ∑ l, u (.inr (.inl (.inr (.inl (w, some l))))) * analytic_ideal_condition_1 Γ u 1 l Γ.i₀
  | some (.inr (.inr t)) => u (.inr (.inr (some ⟨t.1, t.2.1⟩))) * valuation_tuple_equivalent Γ u t.1 t.2.2 - u (.inr (.inr (some ⟨t.1, t.2.2⟩))) * valuation_tuple_equivalent Γ u t.1 t.2.1
theorem aeval_coordinate [Algebra ℤ A] (o) : aeval (R := ℤ) u (determinant_product_equations Γ X o) = determinant_product_equations Γ u o := by
  have p : ∀ a l i, aeval (R := ℤ) u (analytic_ideal_condition_1 Γ X a l i) = analytic_ideal_condition_1 Γ u a l i := fun a l i =>
    (map_separating_valuation_expression (aeval u : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom _ _).trans (congrArg₂ finite_of_separating_valuations (funext fun _ => aeval_X u _) (funext fun _ => aeval_X u _))
  have d : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → τ → MvPolynomial (is_projective_tensor_power Γ) ℤ), aeval u (of f).det = (of fun i l => aeval u (f i l)).det :=
    fun f => AlgHom.map_det _ _
  rcases o with _ | _ | _ | _ <;> simp only [determinant_product_equations, valuation_tuple_equivalent, map_mul, map_sub, map_sum, map_prod, aeval_X, p, d]
end
attribute [local irreducible] SeparatingRingProjections finite_of_separating_valuations in
theorem separating_determinant_product_equations (h : M ≤ m) (h' : g₁ ≤ m) (o) : SeparatingRingProjections 12 m (determinant_product_equations Γ X o) := by
  have l := Γ.le
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have c : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => card_fun_le_shifted_bound exists_least_finite_coeff_set (exists_least_finite_coeff_set (by have := r a; omega))
  have p : ∀ a l i, SeparatingRingProjections 4 m (analytic_ideal_condition_1 Γ X a l i) := fun a l i => separating_projections_step h (by have := a.2; omega) (fun _ => separating_ring_projections_var _) fun _ => separating_ring_projections_var _
  have s : ∀ a J, SeparatingRingProjections 7 m (valuation_tuple_equivalent Γ X a J) := fun a J => separating_sum (c a 4) fun T => (separating_ring_projections_var _).mul (separating_prod exists_least_finite_coeff_set fun i => p _ _ _)
  rcases o with _ | _ | _ | _ <;> rw [determinant_product_equations]
  · exact (SeparatingRingProjections.mul (j := 9) (separating_prod (card_prod_le_succ exists_least_finite_coeff_set exists_least_finite_coeff_set) fun _ => separating_ring_projections_var _) (SeparatingRingProjections.mul (separating_prod exists_least_finite_coeff_set fun a => (separating_projections_det (exists_least_finite_coeff_set (by have := r a; omega))
      fun _ _ => p _ _ _).mul (separating_projections_det (c a 2) fun _ _ => separating_ring_projections_var _)) (separating_prod (normalized_inverse_option (card_sigma_fin_two_le fun a => c a 3)) fun _ => separating_ring_projections_var _))).up
  · exact (SeparatingRingProjections.fg_adjoin_and_is_transcendence_basis (j := 5) (p _ _ _).up ((separating_ring_projections_var _).mul (p _ _ _))).up
  · exact (((separating_ring_projections_var _).mul ((separating_ring_projections_var _).mul (p _ _ _))).fg_adjoin_and_is_transcendence_basis (separating_sum exists_least_finite_coeff_set fun _ => (separating_ring_projections_var _).mul (p _ _ _))).up
  · exact (((separating_ring_projections_var _).mul (s _ _)).fg_adjoin_and_is_transcendence_basis ((separating_ring_projections_var _).mul (s _ _))).up
theorem weighted_residue_bound {a x : ℕ} (h : a ≤ 9 * x + 999) : T a x ≤ W x := (recursive_growth_le a x).trans (refinement_mono_left
  ((show a + x + 4 ≤ 10 * (x + 200) by omega).trans (box_integer_coordinates (tensor_sum_mem_of_mul_left (j := 0) (m := x) adjoint_relation_of_comparison adjoint_relation_of_comparison))) 1)
theorem mem_pow_of_le {x y : ℕ} (h : x ≤ y) : W x ≤ W y := refinement_mono_left (transform_mono le_rfl h) 1
theorem self_le_growth (x : ℕ) : x ≤ W x := (le_iterate 0 x).trans (weighted_residue_bound zero_le)
theorem app_100 {h e s t k w m U V : ℝ} (e0 : 0 < e) (l : m ≤ e) (wei_121 : 0 ≤ w * U) (q : e * h ≤ (s + 1) * e * (s * (k * U)) + m * (w * U) +
    e * ((s + t) * (k * U) + V)) : h ≤ ((s + 1) * s * k + w + (s + t) * k) * U + V :=
  le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right l wei_121]) e0

attribute [local irreducible] W ArithmeticPolynomials_5.T finite_of_separating_valuations affineHeight_1 in
set_option maxHeartbeats 1600000 in
theorem symplectic_action_chordal_properties : chordal_properties_of_symplectic_action := fun inner_pow_adjoint gen h_arg_12289 even_theta_relations_of_arithmetic_data M κ δ D k G ok k' j m G₀ U transfer_of_algebraic_independent_images integral_matrix_hypotheses_transfer wei_130 symmetric_shear_conjugation g1 dedekind_valuation_condition_1 low R => by
  have analytic_at_of_local_condition := ok.le
  have l1 := R.le
  have exists_square_decomposition_of_quartic := (le_iterate 50 j).trans wei_130
  have two := D.two
  obtain ⟨Γ⟩ := gen M κ δ k' j G₀ U D R (by omega) integral_matrix_hypotheses_transfer m wei_130 (inner_pow_adjoint M κ δ k' j G₀ U D R (by omega) integral_matrix_hypotheses_transfer)
  obtain ⟨nil, snoc⟩ := h_arg_12289 M κ δ k' j G₀ U D R (by omega) integral_matrix_hypotheses_transfer (W (W m)) symmetric_shear_conjugation
  have exi_119 := Γ.le.trans wei_130
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have cf : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => card_fun_le_shifted_bound exists_least_finite_coeff_set (exists_least_finite_coeff_set (by have := r a; omega))
  have wl : ∀ a n, k' ≤ n → Γ.w a ≤ T 2 n := fun a n h => (Γ.weight_add_degree_le a).trans (tensor_sum_mem_of_mul_left adjoint_relation_of_comparison ((add_assoc _ _ _).trans_le (period_uniformization_trans adjoint_relation_of_comparison adjoint_relation_of_comparison)))
  obtain ⟨c, φ, H⟩ := even_theta_relations_of_arithmetic_data Γ.L _ _ (uniform_lie_comparison Γ) (binary_lie_comparison_property Γ) (FiniteRelationWitnesses Γ) (Fin 2) _ (fun a => Fin m → Fin (Γ.r a)) Γ.n (T (9 * m + 120) m) (δ ^ m) Γ.Isr_100 Γ.v
    (reindex_sigma_of_admissible R m ∘ Γ.S) (Sum.elim (fun t => Γ.c t.1 t.2.1 t.2.2) (Sum.elim (fun t => Γ.d t.1 t.2) fun t => Γ.C t.1 t.2.1 t.2.2)) Γ.p (determinant_product_equations Γ X)
    (fun a J => some ⟨a, J⟩) none (fun a => optional_place_transition R (Γ.w a) m X) R.b ok.deg Γ.scalar_tower_polynomial_comparison Γ.pro_100
    (box_integer_coordinates (period_uniformization_trans (j := 8) (period_uniformization_trans (period_uniformization_trans (sum_sub_add_eq_card_mul (card_sigma_fin_two_le fun a => card_prod_le_succ (exists_least_finite_coeff_set (by have := r a; omega)) (card_fun_le_shifted_bound exists_least_finite_coeff_set (exists_least_finite_coeff_set (by have := a.2; omega))))
      (sum_sub_add_eq_card_mul (card_prod_le_succ (card_prod_le_succ exists_least_finite_coeff_set exists_least_finite_coeff_set) (normalized_inverse_option exists_least_finite_coeff_set)) (card_sigma_fin_two_le fun a => card_prod_le_succ (cf a 0) (cf a 0)))) (normalized_inverse_option (card_sigma_fin_two_le fun a => cf a 2))) (pow_le_double_pow adjoint_relation_of_comparison adjoint_relation_of_comparison))
      ((Fin.sum_univ_two _).trans_le (period_uniformization_trans (period_uniformization_trans (cf 0 4) (card_prod_le_succ (normalized_inverse_option exists_least_finite_coeff_set) (card_fun_le_shifted_bound exists_least_finite_coeff_set exists_least_finite_coeff_set))) (period_uniformization_trans (cf 1 4) (card_prod_le_succ (normalized_inverse_option exists_least_finite_coeff_set) (card_fun_le_shifted_bound exists_least_finite_coeff_set exists_least_finite_coeff_set)))))))
    (pow_pos (by omega) m) (Sum.rec (fun _ => Γ.deg.1 _ _ _) (Sum.rec (fun _ => Γ.deg.2.1 _ _) fun _ => Γ.deg.2.2.1 _ _ _)) Γ.deg.2.2.2
    (fun o => (separating_determinant_product_equations Γ (by omega) wei_130 o).up) (fun a o => (separating_projections_transition R (by omega) (by omega) le_rfl le_rfl (box_integer_coordinates (wl a m (by omega))) o).up)
    (fun o => by
      rw [aeval_coordinate]
      rcases o with _ | l | w | t <;> simp only [determinant_product_equations, valuation_tuple_equivalent, analytic_ideal_condition_1, Sum.elim_inl, Sum.elim_inr, ← Γ.hP, sub_eq_zero]
      exacts [iff_of_false (mul_ne_zero (prod_ne_zero_iff.2 fun w _ => (Γ.hd w).1) (mul_ne_zero (prod_ne_zero_iff.2 fun a _ =>
        mul_ne_zero (Γ.ind a) (Γ.det a)) (prod_ne_zero_iff.2 fun o _ => Γ.ne o))) fun h => h rfl, iff_of_true (Γ.aeval_factorization l) nofun,
        iff_of_true (Γ.hd w).2 nofun, iff_of_true (Γ.prop _ _ _) nofun]) (Γ.ne none) fun a J => by
      rw [funext (aeval_relation_at_coordinates R (Γ.w a) m Γ.v)]; exact Γ.reg a J
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → Fin (M + 1) → matrix_index_space) → is_projective_tensor_power Γ → base_field, ∀ z, u z =
    Sum.elim (fun l => ((Sum.elim R.b z.uncurry l : matrix_index_space) : base_field)) (Sum.elim c (φ z.uncurry)) := ⟨_, fun _ => rfl⟩
  replace H := fun (z : Fin m → Fin (M + 1) → matrix_index_space) (h : ∀ i, (fun l => (z i l : base_field)) ∈ D.P (W (W m)) ∧ z i (R.e 0) = 1 ∧
      eval (fun l => (z i l : base_field)) R.Δ ≠ 0) => H z.uncurry (u z) (hu z) (by
    convert Γ.spec (fun i l => z i l) fun i => ⟨(h i).1.2.1, congrArg Subtype.val (h i).2.1, (h i).2.2⟩ using 1
    rw [hu]; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  simp only [aeval_coordinate, aeval_relation_at_coordinates] at H
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ k' := Nat.one_le_cast.2 (by omega)
  have hb : ∀ i, affineHeight_1 ![1, (R.b i : base_field)] ≤ k' * U := fun i => by
    rw [show ![1, (R.b i : base_field)] = algebraMap matrix_index_space base_field ∘ ![1, R.b i] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), C.HomogeneousCoordinates.affine_height_embedding_1]
    exact R.low i
  have mollify_support_and_fderiv : δ ^ m * 1 ≤ W (W m) := ((mul_one _).trans_le ((flat_local_transfer_1 2 0 ((Le.measure_singleton_eq_zero adjoint_relation_of_comparison).pow (Le.measure_singleton_eq_zero adjoint_relation_of_comparison)) le_rfl).trans
    (weighted_residue_bound (x := m) (by omega)))).trans (self_le_growth _)
  have lw : ∀ x ∈ D.P 1, affineHeight_1 x ≤ U := fun x h => one_mulVec x ▸ low x h
  have ww : W (T 9 (T (9 * m + 120) m)) ≤ W (W m) := mem_pow_of_le ((growth_comp_le le_rfl).trans (weighted_residue_bound (by omega)))
  have H2 := fun z h (e : ¬ Exceptional_1 (W (W m)) (Sum.elim R.b (Function.uncurry z) ∘ reindex_sigma_of_admissible R m)) => (H z h).2 (k' * U)
    (one_le_mul_of_one_le_of_one_le shifted_commutator_sandwich_eq_zero dedekind_valuation_condition_1)
    (fun ⟨Q, a, b, d⟩ => e (B.PolynomialElimination_1.exists_polynomial_lift_with_support Γ.S Γ.S.injective (fun _ => rfl) ⟨Q, a, C.PolynomialCoefficients_5.bounded_mono_3 ww b, d⟩)) (by
      rw [hu]
      refine Sum.rec hb fun p => le_trans ?_ (((EmbeddingParameters.affine_height_comp_le _ ![R.e 0, p.2]).trans (lw _ (D.dist_le_of_approximates_linear (le_trans (Nat.mul_pos (pow_pos (by omega) m) one_pos) mollify_support_and_fderiv) (h p.1).1))).trans
        (le_mul_of_one_le_left (by linarith) shifted_commutator_sandwich_eq_zero))
      exact le_of_eq (congrArg affineHeight_1 (funext (Fin.forall_fin_two.2 ⟨congrArg Subtype.val (h p.1).2.1.symm, rfl⟩))))
  have exists_unit_intertwiner_2 : ∀ l < m, ∀ x, g_of_lefschetz_and_symmetric_operators R (W (W m)) l x → ∃ H, D.uniform_polynomial_criterion (W (W (W m))) H ∧ ∀ z ∈ D.P (W (W (W m))), eval z H ≠ 0 → g_of_lefschetz_and_symmetric_operators R (W (W m)) (l + 1) (Fin.snoc x z) :=
    fun l q x h => (snoc l x h).imp fun H a => ⟨⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans ((growth_comp_le (k := 2) (by
      have := (self_le_growth m).trans (self_le_growth _)
      exact period_uniformization_trans (period_uniformization_trans adjoint_relation_of_comparison adjoint_relation_of_comparison) (tensor_sum_mem_of_mul_left adjoint_relation_of_comparison adjoint_relation_of_comparison))).trans (weighted_residue_bound (by omega))), b.2⟩⟩, fun z h => a.2 z (D.dist_le_of_approximates_linear (self_le_growth _) h)⟩
  obtain ⟨_, _, z₀, h₀, e₀⟩ : ∃ x, g_of_lefschetz_and_symmetric_operators R (W (W m)) m x := Nat.le_induction (P := fun l _ => l ≤ m → ∃ x, g_of_lefschetz_and_symmetric_operators R (W (W m)) l x)
    (fun _ => ⟨_, nil⟩) (fun l _ i q => (i (by omega)).elim fun x h => (exists_unit_intertwiner_2 l q x h).elim fun H a =>
      (ok.dense H ⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans g1, b.2⟩⟩).elim fun z b => ⟨_, a.2 z (D.dist_le_of_approximates_linear g1 b.1) b.2⟩) m m.zero_le le_rfl
  replace h₀ := fun i => (h₀ i).2.2
  have n₀ := (H2 z₀ h₀ e₀).1
  simp only [determinant_product_equations, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n₀
  obtain ⟨P, hP⟩ : ∃ P : ∀ a, Fin (Γ.r a) → OrthogonalTripotentDecomposition M base_field, ∀ a l, P a l = C.exists_homogeneous_of_bounded_polynomial fun μ => c (.inl ⟨a, l, μ⟩) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a l, (P a l).IsHomogeneous (Γ.E + 1 + a) := fun a l => hP a l ▸ homogeneous_of_coeff_family _
  have ev : ∀ z a l i, analytic_ideal_condition_1 Γ (u z) a l i = aeval (fun l => (z i l : base_field)) (P a l) := fun z a l i => by rw [hP, base_change_evaluation, hu]; rfl
  have unit_of_sub_mem_nonunits : ∀ z t, u z (.inr (.inl t)) = c t := fun z t => by rw [hu]; rfl
  have mem_of_differential_valuation : ∀ z t, u z (.inl (.inr t)) = z t.1 t.2 := fun z t => by rw [hu]; rfl
  have hx : ∀ i l, (X i * P 0 l).IsHomogeneous (Γ.E + 1 + 1) := fun i l => by
    rw [mul_comm]
    exact (hom 0 l).mul (isHomogeneous_X base_field i)
  have exists_computable_phase_bound : ∀ Q : OrthogonalTripotentDecomposition M base_field, Q.IsHomogeneous (Γ.E + 1 + 1) → ∀ o, (∀ y : Fin (M + 1) → matrix_index_space, determinant_product_equations Γ (u fun _ => y) (some o) =
      aeval (fun l => (y l : base_field)) Q) → Q ∈ D.I := fun Q q o h => by_contra fun n => by
    obtain ⟨d0, e, d1, d2⟩ := R.off
    obtain ⟨x, a, b⟩ := ok.dense (Q * (R.Δ * X (R.e 0))) ⟨fun t => (D.prime.mem_or_mem t).elim n fun t => (D.prime.mem_or_mem t).elim d0
      fun t => X_ne_zero _ (R.ind (X 0) (by rwa [rename_X])), _, le_trans ((period_uniformization_trans (j := 0) adjoint_relation_of_comparison adjoint_relation_of_comparison).trans ((weighted_residue_bound (x := m) (by omega)).trans
        ((self_le_growth _).trans (self_le_growth _)))) g1, q.mul (d2.mul (isHomogeneous_X _ _))⟩
    simp only [map_mul, eval_X, mul_ne_zero_iff] at b
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_normalized_projective_vector a b.2.2
    rw [h_le_4472, CompatibleValuationFamily.ev_algebra_map_mul q, CompatibleValuationFamily.ev_algebra_map_mul d2] at b
    exact right_ne_zero_of_mul b.1 ((h y).symm.trans ((H _ fun _ => ⟨D.dist_le_of_approximates_linear ((self_le_growth _).trans g1) y2, mixed_anticommutator_eq_scaled_delta, right_ne_zero_of_mul b.2.1⟩).1 o))
  refine ⟨⟨⟨Γ.E, Γ.r, P, hom, fun a => Fintype.linearIndependent_iff.2 fun t e => congrFun (eq_zero_of_mulVec_eq_zero (n₀.2.1 a).1
    (funext fun i => ?_)), le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => Submodule.subset_span ⟨Γ.complexity_select_option l,
      (Ideal.Quotient.eq.2 (exists_computable_phase_bound _ ((hom 1 l).sub (hx _ _)) (.inl l) fun y => by
        simp only [determinant_product_equations, ev, mem_of_differential_valuation, map_sub, map_mul, aeval_X])).symm⟩)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun w => ?_)), Γ.pos⟩,
    Γ.le, fun a => of fun J J' => c (.inr (.inr ⟨a, J, J'⟩)), fun a => by simpa only [unit_of_sub_mem_nonunits] using (n₀.2.1 a).2, g_of_lefschetz_and_symmetric_operators R (W (W m)), nil,
    fun l x t t0 ⟨s, z, h, e⟩ => ⟨fun i => t i * s i, z, fun i => ⟨mul_ne_zero (t0 i) (h i).1, by rw [mul_smul, ← (h i).2.1], (h i).2.2⟩, e⟩,
    exists_unit_intertwiner_2, fun x ⟨s, z, h, e⟩ a => ?_⟩⟩
  · have : aeval (fun l => (z₀ (Γ.em a i) l : base_field)) (∑ l, t l • P a l) = 0 := (h₀ _).1.2.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((map_sum (Ideal.Quotient.mkₐ base_field D.I) _ _).trans e))
    simpa only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, of_apply, ev, mul_comm, Pi.zero_apply] using this
  · have := Ideal.Quotient.eq.2 (exists_computable_phase_bound (c (.inr (.inl (w, none))) • (X w.1 * P 0 w.2) - ∑ l, c (.inr (.inl (w, some l))) • P 1 l)
      ((homogeneousSubmodule _ base_field _).sub_mem (Submodule.smul_mem _ _ (hx _ _)) (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (hom 1 l))) (.inr (.inl w)) fun y => by
          simp only [determinant_product_equations, ev, mem_of_differential_valuation, unit_of_sub_mem_nonunits, map_sub, map_mul, map_sum, map_smul, smul_eq_mul, aeval_X])
    refine (Submodule.smul_mem_iff _ ((unit_of_sub_mem_nonunits z₀ _).symm.trans_ne (n₀.1 w))).1 ?_
    rw [show c (.inr (.inl (w, none))) • Ideal.Quotient.mk D.I (X w.1 * P 0 w.2) = ∑ l, c (.inr (.inl (w, some l))) •
      Ideal.Quotient.mk D.I (P 1 l) from this.trans (map_sum (Ideal.Quotient.mkₐ base_field D.I) _ _)]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h' := fun i => (h i).2.2
  obtain ⟨n, q⟩ := H2 z h' e
  simp only [determinant_product_equations, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n
  replace q := q a fun O b => by
    choose l p using fun i => exists_sup_coordinate_valuation O (z i)
    refine ⟨∏ i, X (.inr (i, l i)) ^ Γ.w a, (sup_coordinate_valuation_prod_bound R O _ _ _).trans ?_⟩
    rw [max_eq_left (show sup_coordinate_valuation O (Sum.elim R.b z.uncurry ∘ .inl) ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b i)),
      one_pow, one_mul, map_prod, map_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => (congrArg (· ^ _) (cont_diff_and_polynomial_of_linear_generators R ok (h' i).1 O b m)).trans (by rw [p, map_pow, aeval_X, map_pow, pow_right_comm]; rfl)
  obtain ⟨t, ht⟩ : ∃ t : base_field, (of fun J J' => c (.inr (.inr ⟨a, J, J'⟩))) *ᵥ exists_ring_model_of_product_independence (P a) x = t • fun J => u z (.inr (.inr (some ⟨a, J⟩))) := by
    rcases isEmpty_or_nonempty (Fin m → Fin (Γ.r a)) with _ | ⟨⟨J₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨(∏ i, s i ^ (Γ.E + 1 + a)) * (valuation_tuple_equivalent Γ (u z) a J₀ / u z (.inr (.inr (some ⟨a, J₀⟩)))), funext fun J => ?_⟩
    have ist_101 : u z (.inr (.inr (some ⟨a, J₀⟩))) * valuation_tuple_equivalent Γ (u z) a J = u z (.inr (.inr (some ⟨a, J⟩))) * valuation_tuple_equivalent Γ (u z) a J₀ :=
      sub_eq_zero.1 ((H z h').1 (.inr (.inr ⟨a, J₀, J⟩)))
    show _ = _ * _ * u z (.inr (.inr (some ⟨a, J⟩)))
    rw [mul_assoc, div_mul_eq_mul_div, mul_comm (valuation_tuple_equivalent Γ _ a J₀), ← ist_101, mul_div_cancel_left₀ _ (n.2.2 _), valuation_tuple_equivalent, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_left_comm, unit_of_sub_mem_nonunits, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [ev, (h i).2.1]; exact CompatibleValuationFamily.ev_algebra_map_mul (hom a _) _ _)
  have evr_100 : affineHeight_1 (optional_place_transition R (Γ.w a) m (u z ∘ .inl)) ≤ (R.s + 1) * (δ ^ m : ℕ) * (R.s * (k' * U)) + m * (Γ.w a * U) := by
    rw [hu]
    refine (affine_height_outer_product_le (fun o : Option (Fin R.s) => o.elim 1 (fun i => (R.b i : base_field)) ^ ((R.s + 1) * δ ^ m)) fun J : Fin m → Fin (M + 1) =>
      ∏ i, (fun x l => finite_of_separating_valuations ((fun i => (R.b i : base_field)) ∘ R.f l) x)^[m] (fun l => (z i l : base_field)) (J i) ^ Γ.w a).trans (add_le_add ?_
        ((affine_height_prod_le_sum m fun i l => (fun x l => finite_of_separating_valuations ((fun i => (R.b i : base_field)) ∘ R.f l) x)^[m] (fun l => (z i l : base_field)) l ^ Γ.w a).trans
          ((sum_le_card_nsmul _ _ (Γ.w a * U) fun i _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]))))
    · rw [affine_height_pow, Nat.cast_mul, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left ((affine_height_le_sum_pair_heights _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans_eq
        (by rw [card_fin, nsmul_eq_mul]))) (by positivity)
    · obtain ⟨t, y, p, e⟩ := iterate_eq_smul R ok m 1 (D.dist_le_of_approximates_linear mollify_support_and_fderiv (h' i).1)
      rw [affine_height_pow, e]
      exact mul_le_mul_of_nonneg_left ((affine_height_smul_le t y).trans (lw y p)) (Nat.cast_nonneg _)
  rw [Fintype.card_fin] at q
  refine (congrArg affineHeight_1 ht).trans_le ((affine_height_smul_le _ _).trans (le_trans (le_of_eq (congrArg affineHeight_1 (funext fun J => congrFun (hu z) _))) ((app_100 (Nat.cast_pos.2 (pow_pos
    (by omega) m)) (Nat.cast_le.2 (Nat.lt_pow_self two).le) (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (q.trans (add_le_add evr_100 le_rfl))).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (by linarith)) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ww) (zero_le_one.trans lie_coordinate_transform.one))))))
  exact_mod_cast (period_uniformization_trans (j := 6) (box_integer_coordinates (period_uniformization_trans (tensor_sum_mem_of_mul_left (tensor_sum_mem_of_mul_left adjoint_relation_of_comparison adjoint_relation_of_comparison) adjoint_relation_of_comparison) (wl a k' le_rfl))) (tensor_sum_mem_of_mul_left adjoint_relation_of_comparison adjoint_relation_of_comparison) :
    (R.s + 1) * R.s * k' + Γ.w a + (R.s + 1) * k' ≤ T 7 k')

end
end AlgebraicCoordinates.P
