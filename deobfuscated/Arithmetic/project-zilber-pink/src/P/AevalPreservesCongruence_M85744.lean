import P.DistLeOfRareResidueError_M22062

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valued_number_field_extension_property
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.ValuationLinearAlgebra MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {Δ : Subgroup T.G} {x : T.X} {η : T.G} {p : ℕ} {f : T.R} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}

theorem integral_fraction_of_adjoin (x : T.X) : ∃ ε, BoundedMatrixComparison x ε ∧ ∀ j f, T.ideal_tuple_condition j f → ε f = T.ev x f * j := ⟨.mk' (fun f => T.ev x ((T.recursive_weight_bound f).derivative.eval 1))
  fun f g => by simp, ⟨fun f g => by simp [weight_polynomial_eval_one, mul_comm, add_comm], fun a => by simp [Polynomial.algebraMap_apply]⟩,
  fun j f h => by simp [weight_eq_monomial h, Polynomial.derivative_monomial]⟩
theorem valuation_reduction_of_ideal_tuple (G : PairedRepresentationBounds m V p) {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s δ Φ φ} (exists_valuation_comparison_family : Inv_100 p r x s δ Φ φ) (c : valuation_relation_condition m V x I τ) {j : ℕ}
    (d : T.ideal_tuple_condition j f) (i : CompatibleRingLift V (τ f)) (z : V.valuation (T.ev x f) < 1) (n : ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) :
    ∃ i, ∀ v, BoundedMatrixComparison x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 → (∀ b, V.valuation (v (Φ i (m.z (I b)))) < 1) →
      ∀ b, V.valuation (v (m.z (I b))) < 1 := by
  obtain ⟨v, l, ⟨t1, t2⟩, matrix_submodule_bound_combined⟩ := exists_valuation_comparison_family.tg
  obtain ⟨ε, e1, e2⟩ := integral_fraction_of_adjoin x
  obtain ⟨_, _, _, -, g_of_lefschetz_and_symmetric_operators⟩ := G.2
  have tendsto_inv_pow_at_top_zero : ∀ a : V, residue V a = 0 ↔ V.valuation a.1 < 1 := fun a => (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
  have specialize_integer_variables : ∀ i, ε (m.z i) = T.ev x (m.z i) := fun i => by rw [e2 1 _ (m.map_zeta_ratio_inv_action i), Nat.cast_one, mul_one]
  have frame_equiv : ∀ j i, ε (Φ j (m.z i)) = T.ev x (m.z i) := fun j i => by
    rw [e2 1 _ fun t y => show T.ev (t • y) (Φ j _) = _ * T.ev y (Φ j _) by
      rw [(exists_valuation_comparison_family.pf j).pb, (exists_valuation_comparison_family.pf j).pb, T.adjoint_commutator_estimate, smul_smul, mul_comm (s j), mul_smul]
      exact m.map_zeta_ratio_inv_action i t _, (exists_valuation_comparison_family.pf j).pb, (exists_valuation_comparison_family.fix.2 j).1, Nat.cast_one, mul_one]
  let w : Fin (T.n + 1) → T.R →+ ℂ := Fin.cons ε fun i => (v i).toAddMonoidHom
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ a, BoundedMatrixComparison x (w a) := Fin.cases e1 fun i => ⟨t1 i, fun a => show v i _ = 0 by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show v i 1 = 0 by simpa using t1 i 1 1, smul_zero]⟩
  let M : Fin T.n → Matrix (Fin (T.n + 1)) (Fin (T.n + 1)) V := fun j b' b =>
    ⟨_, (separates_of_inseparable_comparison (exists_valuation_comparison_family.pf j) c ((exists_valuation_comparison_family.fix.2 j).1.symm ▸ exists_valuation_comparison_family.fix.1) (projective_filtration_family m V (I b'))).1 (.single b 1)⟩
  have dt : ∀ u (h : BoundedMatrixComparison x u) (q : ∀ b, u (m.z (I b)) ∈ V) g (i : CompatibleRingLift V (τ g)), (residue V ∘ fun b => ⟨_, q b⟩) ⬝ᵥ
      (residue V ∘ fun b => ⟨_, i (.single b 1)⟩) = residue V ⟨u g, (valuation_preserves_integrality_and_smallness G c h i).1 q⟩ := fun u h q g i =>
    ((residue V).map_dotProduct _ _).symm.trans (congrArg _ (Subtype.ext ((map_sum V.subtype _ _).trans (aev_100 G c h g).symm)))
  have q0 : ∀ b, ε (m.z (I b)) ∈ V := fun b => (specialize_integer_variables _).symm ▸ c.1.1 _
  have frame_residual : ¬ V.valuation (ε (m.z (I 0))) < 1 := fun o => c.2.1.elim fun a u => u.2.not_lt (by
    rw [transfer_derivation_bounds, mul_left_comm, map_mul (T.ev x), ← specialize_integer_variables]
    exact valuation_mul_lt_one_of_le_of_lt_1 o (m.eval_mem_of_generators_mem_1 c.1.1 _ (mul_mem (m.mem_submonoid_of_conjugate_period_lattice V a) (relation_mem_top_algebra G I))))
  refine (polynomial_expression_bound_map_of_monomials V V.toSubring (residue V) (fun a => (tendsto_inv_pow_at_top_zero a).1) M (of fun b a => w a (m.z (I b))) (Ne.isUnit fun o => ?_)
    (fun j => Fin.cons 1 (l j)) (fun j => Matrix.ext fun b a => ?_) (fun _ => rfl) (fun j i o => (matrix_submodule_bound_combined j i).2.trans (if_neg o.symm))
    (fun j => ((matrix_submodule_bound_combined j j).2.trans (if_pos rfl)).trans_lt g_of_lefschetz_and_symmetric_operators.derivation_of_leibniz_1.1) (y := residue V ∘ fun b => ⟨_, q0 b⟩)
    (η := residue V ∘ fun b => ⟨_, i (.single b 1)⟩) (fun o => frame_residual ((tendsto_inv_pow_at_top_zero _).1 (congrFun o 0))) (fun j => funext fun b =>
      (dotProduct_comm _ _).trans ((dt ε e1 q0 _ (separates_of_inseparable_comparison (exists_valuation_comparison_family.pf j) c ((exists_valuation_comparison_family.fix.2 j).1.symm ▸ exists_valuation_comparison_family.fix.1) (projective_filtration_family m V (I b))).1).trans
        (congrArg _ (Subtype.ext ((frame_equiv j _).trans (specialize_integer_variables _).symm))))) (fun o => n fun b => (tendsto_inv_pow_at_top_zero _).1 (congrFun o b))
    ((dt ε e1 q0 f i).trans ((tendsto_inv_pow_at_top_zero _).2 ((congrArg _ (e2 j f d)).trans_lt (valuation_mul_lt_one_of_le_of_lt_1 z (natCast_mem V j)))))).imp fun j h u a q evr_100 blm_100 b =>
      (tendsto_inv_pow_at_top_zero ⟨_, q b⟩).1 (congrFun (h _ ((dt u a q f i).trans ((tendsto_inv_pow_at_top_zero _).2 evr_100)) (funext fun b => (dotProduct_comm _ _).trans
        ((dt u a q _ (separates_of_inseparable_comparison (exists_valuation_comparison_family.pf j) c ((exists_valuation_comparison_family.fix.2 j).1.symm ▸ exists_valuation_comparison_family.fix.1) (projective_filtration_family m V (I b))).1).trans ((tendsto_inv_pow_at_top_zero _).2 (blm_100 b))))) b)
  · obtain ⟨a, a0, a1⟩ := exists_mulVec_eq_zero_iff.2 o
    have k : ∀ g, ∑ i, a i * w i g = 0 := fun g => by
      simp only [aev_100 G c (exists_uniform_valuation_bound_of_is_algebraic _) g, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by
        simp only [← mul_assoc, ← Finset.sum_mul]
        exact mul_eq_zero_of_left ((dotProduct_comm a fun i => w i (m.z (I b))).trans (congrFun a1 b)) _
    have shifted_commutator_sandwich_eq_zero := congrFun (t2 (a 0) (fun i => a i.succ) fun i => specialize_integer_variables i ▸ (Fin.sum_univ_succ _).symm.trans (k (m.z i)))
    have := k (m.z (I 0))
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (shifted_commutator_sandwich_eq_zero i) _, add_zero] at this
    exact a0 (funext (Fin.cases ((mul_eq_zero.1 this).resolve_right fun o : ε _ = 0 => frame_residual (by rw [o, map_zero]; exact zero_lt_one)) shifted_commutator_sandwich_eq_zero))
  · rw [mul_diagonal, mul_apply]
    refine ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (aev_100 G c (exists_uniform_valuation_bound_of_is_algebraic a) (Φ j (m.z (I b)))).symm).trans ?_
    exact Fin.cases ((frame_equiv j _).trans ((mul_one _).trans (specialize_integer_variables _)).symm) (fun i => ((matrix_submodule_bound_combined j i).1 _).trans (mul_comm _ _)) a

variable (m V Δ x f) in
def analytic_weight_condition_1 : Prop := f ∈ m.B V ⊥ ∧ (∀ y I τ, valuation_relation_condition m V y I τ → CompatibleRingLift V (τ f)) ∧ padic_matrix_polynomial_condition V Δ x f
theorem analytic_weight_condition_1.aeval_preserves_congruence (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (valuation_specialization_of_integral_generator : preserves_product_and_polynomial m V Δ) (h : analytic_weight_condition_1 m V Δ x f) (a : η ∈ Δ) : analytic_weight_condition_1 m V Δ x (T.ρ η f) :=
  ⟨((valuation_specialization_of_integral_generator η a).1.1 f).2 h.1, fun y I τ c => ((weighted_polynomial_degree T m V p G ((1 : ℂˣ) • η⁻¹ • y)).1 ((one_smul ℂˣ (η⁻¹ • y)).symm ▸ ((valuation_specialization_of_integral_generator _ (inv_mem a)).1.2 y).2 c.1)).elim
    fun _ ⟨_, c'⟩ => (value_direct_sum_ge_log_card G (fun x f => by rw [one_smul, eval_action]) c.2.2.1 c' ((valuation_specialization_of_integral_generator η a).2 y I τ c) f).1 (h.2.1 _ _ _ c'),
    fun γ b t u => by rw [eval_action, T.adjoint_commutator_estimate, ← mul_smul]; exact h.2.2 _ (mul_mem (inv_mem a) b) t u⟩
theorem fraction_field_evaluation (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (exists_unique_adic_variable_lift : differential_height_valuation_condition) (eg : split_invariant_frame_condition) (G : PairedRepresentationBounds m V p) (valuation_specialization_of_integral_generator : preserves_product_and_polynomial m V Δ) (le : m.Γ ≤ Δ) (pt : m.WittCoordinateLift V x) (definable_coordinate_bounds : m.cartier_image_condition Alg_100 x)
    (h : analytic_weight_condition_1 m V Δ x f) (a : η ∈ Δ) (c : valuation_relation_condition m V (η • x) I τ) {v} (d : BoundedMatrixComparison (η • x) v) (q : ∀ b, v (m.z (I b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, padic_matrix_polynomial_condition V Δ x g → V.valuation (v g) < 1) : V.valuation (v f) < 1 := by
  have k := fun γ (b : γ ∈ m.Γ) => h.aeval_preserves_congruence weighted_polynomial_degree G valuation_specialization_of_integral_generator (le b)
  obtain ⟨A, l, e, fx⟩ := eg T m V p G _ I τ c (cartier_image_smul definable_coordinate_bounds η) {f} fun g b γ o => Finset.mem_singleton.1 b ▸ (k γ o).2.1 _ _ _ c
  have l' : m.Ari_100 A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_valuation_separator_3 G l e c.1 (cartier_image_smul definable_coordinate_bounds η)
  obtain ⟨_, _, _, -, g_of_lefschetz_and_symmetric_operators⟩ := G.2
  have := m.lie_germ_compatible l.1
  have := Fintype.ofFinite (m.lie_germ_condition A)
  have spec_sup_to_inverse : u * f ∈ m.B V A := mul_mem u1 (m.sum_smul_div_pow_mem.2 ⟨fx f (Finset.mem_singleton_self f), (m.sum_smul_div_pow_mem.1 h.1).2⟩)
  have s : ∀ γ ∈ m.Γ, V.valuation (T.ev (η • x) (T.ρ γ f) * v (T.ρ γ u)) < 1 := fun γ b => valuation_mul_lt_one_of_le_of_lt_1
    (one_smul ℂˣ (η • x) ▸ (k γ b).2.2 η a 1 (map_one _)) ((valuation_preserves_integrality_and_smallness G c d ((exists_unique_adic_variable_lift T m V p G A l.1 l.2.1 e).1 _ _ _ c _ (l'.trace_span_of_paired_scalars V b u1))).1 q)
  have := z _ (g_of_lefschetz_and_symmetric_operators.exi_104 (analytic_pullback_of_unit_mul (m := m) (m.sum_smul_div_pow_mem.1 spec_sup_to_inverse).1).1 (m.sum_smul_div_pow_mem.1 (sum_mem fun g _ => l'.trace_span_of_paired_scalars V g.out.2 spec_sup_to_inverse)).2) fun γ b t o => by
    rw [map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun g _ => ?_
    rw [map_mul, map_mul, mul_comm]
    exact valuation_mul_lt_one_of_le_of_lt_1 ((k _ g.out.2).2.2 γ b t o) (PadicComplexRealization.eval_mem_of_generators_mem (exists_smul_projective_repr o (((valuation_specialization_of_integral_generator γ b).1.2 x).2 pt)).1 (l'.trace_span_of_paired_scalars V g.out.2 u1))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (QuotientGroup.mk 1)), differential_elimination_bound (m.sum_smul_div_pow_mem.1 spec_sup_to_inverse).1, map_add, map_sum, map_mul, d.1] at this
  have := V.valuation.map_sub_lt (V.valuation.map_sub_lt this (V.valuation.map_sum_lt (s := Finset.univ.erase (QuotientGroup.mk 1 : m.lie_germ_condition A))
    (f := fun g => v (T.ρ g.out.1 (u * f))) one_ne_zero fun g o => by
      rw [map_mul, d.1]
      exact V.valuation.map_add_lt (valuation_mul_lt_one_of_le_of_lt_1 (triple_sub_one_mul_eq_zero _ g.out.2 fun b => (Finset.mem_erase.1 o).1 ((QuotientGroup.out_eq' g).symm.trans
        (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using b)))) ((valuation_preserves_integrality_and_smallness G c d ((k _ g.out.2).2.1 _ _ _ c)).1 q))
        (s _ g.out.2))) (s 1 (one_mem _))
  simpa [mem_subfield_of_algebraic_sequence] using this
theorem derivation_of_leibniz_1 (weighted_polynomial_degree : ratio_data_of_finite_fiber_images) (exists_unique_adic_variable_lift : differential_height_valuation_condition) (eg : split_invariant_frame_condition) (G : PairedRepresentationBounds m V p) (valuation_specialization_of_integral_generator : preserves_product_and_polynomial m V Δ) (le : m.Γ ≤ Δ) (definable_coordinate_bounds : m.cartier_image_condition Alg_100 x) (h : analytic_weight_condition_1 m V Δ x f)
    (c : valuation_relation_condition m V x I τ) {s δ Φ} (pb : Int_100 s δ Φ) (fx : s • δ • x = x) (j : ∀ v, BoundedMatrixComparison x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 →
      (∀ b, V.valuation (v (Φ (m.z (I b)))) < 1) → ∀ b, V.valuation (v (m.z (I b))) < 1) (a : η ∈ Δ) (a' : δ * η * δ⁻¹ ∈ Δ) {I' τ'}
    (c' : valuation_relation_condition m V (η • x) I' τ') {v} (d : BoundedMatrixComparison (η • x) v) (q : ∀ b, v (m.z (I' b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, padic_matrix_polynomial_condition V Δ x g → V.valuation (v g) < 1) (z' : ∀ i, V.valuation (v (Φ (m.z i))) < 1) (i : m.κ) :
    V.valuation (v (m.z i)) < 1 := by
  have d' := d.comp (T.ρ η) fun g => T.eval_smul_transform η g x
  obtain ⟨I₂, τ₂, c₂⟩ := (weighted_polynomial_degree T m V p G _).1 (((valuation_specialization_of_integral_generator _ a').1.2 x).2 c.1)
  rw [← action_inv_apply η (m.z i)]
  refine (valuation_preserves_integrality_and_smallness G c d' ((valuation_specialization_of_integral_generator _ (inv_mem a)).2 _ _ _ c i)).2 (j _ d' (fun b => (valuation_preserves_integrality_and_smallness G c' d ((valuation_specialization_of_integral_generator η a).2 _ _ _ c' _)).1 q)
    (fraction_field_evaluation weighted_polynomial_degree exists_unique_adic_variable_lift eg G valuation_specialization_of_integral_generator le c.1 definable_coordinate_bounds (h.aeval_preserves_congruence weighted_polynomial_degree G valuation_specialization_of_integral_generator a) a c' d q z) fun b => ?_)
  have := (valuation_preserves_integrality_and_smallness G c₂ (d.comp Φ fun g => (pb _ g).trans (by rw [frame_map_neg fx])) ((valuation_specialization_of_integral_generator _ a').2 _ _ _ c₂ (I b))).2 fun b => z' _
  exact (congrArg (V.valuation <| v ·) (show T.ρ η (Φ (m.z (I b))) = Φ (T.ρ (δ * η * δ⁻¹) (m.z (I b))) by
    rw [realization_intertwines_conjugate_action pb, show δ⁻¹ * (δ * η * δ⁻¹) * δ = η by group])).trans_lt this

end finite_scale_index.valued_number_field_extension_property
