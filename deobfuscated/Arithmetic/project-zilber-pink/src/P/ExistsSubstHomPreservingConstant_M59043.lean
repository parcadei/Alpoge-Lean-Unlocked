import P.DetRenameUpdateEqUpdateRow_M55008

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.P
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.IntegralValuations finite_scale_index.IntegralValuations.P finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T}
variable {s : ℂˣ} {g : T.G} {Φ : InvariantTensorStabilizer T}

theorem valuation_prime_lt_one_1 (G : PairedRepresentationBounds m V p) : V.valuation p < 1 := let ⟨_, _, _, _, _, h⟩ := G; h.derivation_of_leibniz_1.1
theorem realization_intertwines_conjugate_action (b : Int_100 s g Φ) (γ : T.G) (f : T.R) : T.ρ γ (Φ f) = Φ (T.ρ (g * γ * g⁻¹) f) := eq_of_agree_on_eigenvectors fun y => by
  rw [eval_action, b, b, eval_action, T.adjoint_commutator_estimate]; simp [mul_smul]
theorem fixed_of_conjugate_fixed (b : Int_100 s g Φ) {f : T.R} (h : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : Φ f ∈ T.exists_base_coordinates_of_galois_stable_line (exists_alg_equiv_of_fixed_values g A) := fun γ r => (realization_intertwines_conjugate_action b γ f).trans (congrArg Φ (h _ r))
theorem ideal_tuple_map (b : Int_100 s g Φ) {j : ℕ} {f : T.R} (h : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (Φ f) := fun t y => by
  simp only [b _ f, T.adjoint_commutator_estimate, smul_smul, mul_comm s t]; simpa only [smul_smul] using h t (s • g • y)
theorem subspace_image_mem_open (o : A ∈ T.Op) (g : T.G) : exists_alg_equiv_of_fixed_values g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, r, rfl⟩; simpa [mul_assoc] using r)
theorem linear_combination_kernel_trivial (x : T.X) (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) (h : ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ρ g f = f) : g ∈ A :=
  m.mem_of_fixed_evaluations (x := x) o le a fun f r => by rw [← T.eval_smul_transform g f x, h f r]
theorem paired_frame_bound_of_det {H : Subgroup T.G} (le : H ≤ m.Γ) (o : A ∈ T.Op) : ∃ (ι : Type) (_ : Fintype ι) (γ : ι → T.G), (∀ i, γ i ∈ H) ∧
    (∃ i, γ i ∈ A) ∧ ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, (∀ h ∈ H, ∃ i, T.ρ h f = T.ρ (γ i) f) ∧ ∑ i, T.ρ (γ i) f ∈ T.exists_base_coordinates_of_galois_stable_line H ∧
      ∏ i, T.ρ (γ i) f ∈ T.exists_base_coordinates_of_galois_stable_line H := by
  haveI : (A.subgroupOf H).FiniteIndex := ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) (m.op.2 A o)⟩
  haveI := Fintype.ofFinite (H ⧸ A.subgroupOf H)
  refine ⟨H ⧸ A.subgroupOf H, inferInstance, fun q => q.out, fun q => q.out.2, ⟨(1 : H), ?_⟩, fun f r => ?_⟩
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) 1
    simp only [e, one_mul]; exact t.2
  have k : ∀ h : H, T.ρ (h : H ⧸ A.subgroupOf H).out f = T.ρ h f := fun h => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) h
    rw [e]; exact (rho_mul_apply _ _ _).trans (congrArg _ (r _ t.2))
  have k' : ∀ (h : H) (q : H ⧸ A.subgroupOf H), T.ρ h (T.ρ q.out f) = T.ρ (MulAction.toPerm h q).out f := fun h q => by
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, k]; exact (rho_mul_apply _ _ f).symm
  exact ⟨fun h a => ⟨_, (k ⟨h, a⟩).symm⟩, fun h a => (map_sum _ _ _).trans (Fintype.sum_equiv _ _ _ (k' ⟨h, a⟩)),
    fun h a => (map_prod _ _ _).trans (Fintype.prod_equiv _ _ _ (k' ⟨h, a⟩))⟩
theorem generic_point_equations : intermediate_field_valuation_bounds := by
  rintro T m V p ⟨-, _, _, _, -, h⟩ w u A o y t
  obtain ⟨B, i, l⟩ := m.monomial_circuit_antitone o
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := paired_frame_bound_of_det (m := m) le_rfl l.op
  obtain ⟨q, _, e⟩ := u.exists_common_valuation_denominator B
  choose R maximal_valuation_difference has_prescribed_valuation_weights_1 using fun j => exists_prime_of_valuation_2 (A := B) (t.smul (inv_mem (a1 j))).1
  obtain ⟨j, -, r⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => maximal_valuation_difference i) (I := q)).1 fun b hb => by
    have n := (e (∏ i, ⟨_, l.trace_span_of_paired_scalars V (a1 i) b.2⟩)).1 (q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((Subtype.ext ((m.sum_smul_div_pow_mem.1 b.2).1 _ a2) : ⟨_, l.trace_span_of_paired_scalars V (a1 i₀) b.2⟩ = b).symm ▸ hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    by_contra z
    refine (eval_specialization_eq_eval_1 t.1 ((u ⟨_, h.exi_104 (a3 _ (m.sum_smul_div_pow_mem.1 b.2).1).2.2 (m.sum_smul_div_pow_mem.1 (prod_mem fun i _ => l.trace_span_of_paired_scalars V (a1 i) b.2)).2⟩).2.1 n)).ne ?_
    rw [map_prod, map_prod]
    exact Finset.prod_eq_one fun i k => (is_unit_at_iff_valuation_eq_one V (eval_mem_of_generators_mem t.1 (l.trace_span_of_paired_scalars V (a1 i) b.2))).2 fun v =>
      z (Set.mem_biUnion k ((has_prescribed_valuation_weights_1 i b).2 (eval_action (a i) y b.1 ▸ v)))
  exact ⟨_, inv_mem (a1 j), t.smul (inv_mem (a1 j)), fun f k b => (has_prescribed_valuation_weights_1 j _).1 (r ((e ⟨f, weighted_log_prime_bound i k⟩).2 b))⟩
def RationalBoxApproximation (m : T.PadicComplexRealization) (E : Set T.R) : Subgroup T.G where
  carrier := {γ | γ ∈ m.Γ ∧ ∀ e ∈ E, T.ρ γ e = e}
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun e r => by rw [rho_mul_apply, b.2 e r, a.2 e r]⟩
  one_mem' := ⟨one_mem _, fun e _ => by simp⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, fun e r => (T.ρ γ).injective (by rw [action_inv_apply, a.2 e r])⟩
theorem evaluation_valuation_eq_one (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) :
    V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧ V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨d, -, u⟩ := c.2.1
  have l := fun a h => (V.valuation_le_one_iff _).2 (m.eval_mem_of_generators_mem_1 (K := ⊤) c.1.1 a h)
  rw [transfer_derivation_bounds, map_mul, map_mul] at u
  have a := eq_one_of_one_le_mul_right (l _ (m.mem_submonoid_of_conjugate_period_lattice V d)) (l _ (mul_mem (m.coordinate_mem_of_irreducible_chart V _) (relation_mem_top_algebra G I))) u.ge
  exact ⟨a, eq_one_of_one_le_mul_left (l _ (m.coordinate_mem_of_irreducible_chart V _)) (l _ (relation_mem_top_algebra G I)) (by rw [← map_mul, ← map_mul, a])⟩
variable (inj : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ)
include inj G c
theorem compatible_lift_of_generators {a : T.R} (h : a ∈ m.A V ⊤) : CompatibleRingLift V (τ a) := ((inj T m V p G x).2 I τ c ⟨a, h⟩).1
theorem eq_zero_of_image_eq_zero_1 {f : T.R} (h : τ f = 0) : f = 0 := by
  obtain ⟨w, u, k⟩ := structure_map_mem_centralizer inj T m V p G x I τ c
  obtain ⟨-, _, _, _, -, g_of_lefschetz_and_symmetric_operators⟩ := G
  obtain ⟨a, e⟩ := g_of_lefschetz_and_symmetric_operators.val u (T.ι f)
  obtain rfl | a0 := eq_or_ne a 0
  · exact (map_eq_zero_iff _ local_inclusion_injective).1 (by simpa using e)
  have z : τ (algebraMap Alg_100 _ a⁻¹ * f) = 0 := by rw [map_mul, h, mul_zero]
  have := (k _ (by rw [z]; exact fun _ => zero_mem _)).2.2 (by rw [z]; exact fun _ => by simp)
  rw [map_mul, map_mul, e, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel₀ a0, map_one, map_one, map_one] at this
  exact absurd this (lt_irrefl _)
theorem compatible_lift_of_integral (r : m.cartier_image_condition Alg_100 x) {E : Set T.R} (fin : E.Finite) (hE : ∀ e ∈ E, CompatibleRingLift V (τ e)) {f : T.R} (h : f ∈ T.exists_base_coordinates_of_galois_stable_line (RationalBoxApproximation m E))
    (i : IsIntegral (m.A V ⊤) f) : CompatibleRingLift V (τ f) := by
  let S := (integral_power_series_subring V _).comap (τ : T.R →+* ZeroFreePolydisc T ℂ)
  have pS : ∀ n : ℕ, (p : T.R) ^ n ∈ S := fun n => pow_mem (natCast_mem S p) n
  have k : ∀ y ∈ Subring.closure (T.ι '' ((T.algebraic_relation_of_cofinite_specializations ⊤ ⊤ : Set T.R) ∪ (.range m.z ∪ E))), ∃ (n : ℕ) (a : T.R), p ^ n * a ∈ S ∧ T.ι a = y :=
    fun y t => Subring.closure_induction (by
      rintro _ ⟨_, ⟨a, -, rfl⟩ | ⟨j, rfl⟩ | t, rfl⟩
      · obtain ⟨n, q⟩ := exists_prime_pow_mul_mem V G.1 (valuation_prime_lt_one_1 G) (mem_algebraicClosure_iff.1 a.2)
        exact ⟨n, _, mem_iff_compatible_ring_lift.2 (compatible_lift_of_generators inj G c (by simpa using m.derivation_variable_mem_supported (c := p ^ n * a) (by simpa using q))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (mem_iff_compatible_ring_lift.2 (compatible_lift_of_generators inj G c (m.coordinate_mem_of_irreducible_chart V j))), rfl⟩
      · exact ⟨0, _, mul_mem (pS 0) (mem_iff_compatible_ring_lift.2 (hE _ t)), rfl⟩) ⟨0, 0, by simp, map_zero _⟩ ⟨0, 1, by simp, map_one _⟩ (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a + a', by convert add_mem (mul_mem (pS n') u) (mul_mem (pS n) u') using 1; ring, map_add _ _ _⟩) (by
      rintro _ - ⟨n, a, u, rfl⟩
      exact ⟨n, -a, by simpa using u, map_neg _ _⟩) (by
      rintro _ _ - - ⟨n, a, u, rfl⟩ ⟨n', a', u', rfl⟩
      exact ⟨n + n', a * a', by convert mul_mem u u' using 1; ring, map_mul _ _ _⟩) t
  obtain ⟨y, hy, y', hy', e⟩ := Subfield.mem_closure_iff.1 (exists_finite_dimensional_coordinate_algebra T m E f fin fun γ a b => h γ ⟨a, b⟩)
  obtain ⟨n, a, u, rfl⟩ := k y hy
  obtain ⟨n', b, u', rfl⟩ := k y' hy'
  obtain rfl | exi_122 := eq_or_ne b 0
  · rw [map_zero, div_zero] at e
    rw [(map_eq_zero_iff _ local_inclusion_injective).1 e.symm, map_zero]; exact fun _ => zero_mem _
  obtain rfl : a = f * b := local_inclusion_injective (by rw [map_mul, ← e, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_injective).2 exi_122)])
  obtain ⟨Q, entry_condition, has_maximal_galois_displacement, weighted_value_condition⟩ : ∃ Q, Q ≠ 0 ∧ Q ∈ S ∧ Q * f ∈ S := ⟨p ^ n * (p ^ n' * b), by simp [G.1.ne_zero, exi_122], mul_mem (pS n) u',
    by convert mul_mem (pS n') u using 1; ring⟩
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := i
  refine valuation_extension_hypothesis_holds_1 V _ _ (τ (Q ^ P.natDegree)) (fun z => pow_ne_zero _ entry_condition (eq_zero_of_image_eq_zero_1 inj G c z)) (fun a => ⟨coeff_mem_algebraic_numbers G c r _ a, coeff_mem_algebraic_numbers G c r _ a⟩)
    fun n => mem_iff_compatible_ring_lift.1 ?_
  rw [← map_pow, ← map_mul]
  change _ * _ ∈ S
  rw [← Polynomial.aeval_X_pow (R := m.A V ⊤) (x := f), ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) BinaryPolynomial_1,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ scaled_corrections_mem_valuation_subring)), Finset.mul_sum]
  refine sum_mem fun j t => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ (Finset.mem_range.1 t))
  rw [Algebra.smul_def, mul_left_comm, e, pow_add, mul_assoc, ← mul_pow]
  exact mul_mem (mem_iff_compatible_ring_lift.2 (compatible_lift_of_generators inj G c (Subtype.property _))) (mul_mem (pow_mem has_maximal_galois_displacement _) (pow_mem weighted_value_condition _))
omit inj G c
def update_action_intertwines_projection (n : ℕ) : Fin (n + 1) → MvPowerSeries (Fin n) ℂ := Fin.cons 0 MvPowerSeries.X
theorem constant_coeff_eq_zero_1 (n : ℕ) : ∀ b, constantCoeff (update_action_intertwines_projection n b) = 0 := Fin.cases (map_zero _) fun _ => constantCoeff_X _
theorem mem_range_valuation_eval_map (n : ℕ) : ∀ b, update_action_intertwines_projection n b ∈ (map (valuation_eval_hom_1 V)).range := Fin.cases (zero_mem _) fun b => ⟨.X b, map_X _ _⟩
def exists_subst_hom_preserving_constant {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[Alg_100] MvPowerSeries σ ℂ) :
    T.R →ₐ[Alg_100] MvPowerSeries σ' ℂ := ((substAlgHom (hasSubst_of_constantCoeff_zero z)).restrictScalars Alg_100).comp τ
section
variable {σ σ' : Type} [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ b, constantCoeff (a b) = 0) (τ : T.R →ₐ[Alg_100] MvPowerSeries σ ℂ)
theorem matrix_lift_unique (f : T.R) : exists_subst_hom_preserving_constant z τ f = subst a (τ f) := substAlgHom_apply (hasSubst_of_constantCoeff_zero z) (τ f)
theorem subst_preserving_constant_add {f : T.R} {y : ℂ} {F} (h : τ f = C y + F) : exists_subst_hom_preserving_constant z τ f = C y + subst a F := by
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero z)]
  exact (congrArg (substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)) h).trans ((map_add _ _ _).trans (congrArg (· + _)
    ((substAlgHom (R := ℂ) (hasSubst_of_constantCoeff_zero z)).commutes y)))
theorem constant_coeff_subst_hom (f : T.R) : constantCoeff (exists_subst_hom_preserving_constant z τ f) = constantCoeff (τ f) := by
  rw [subst_preserving_constant_add z τ (add_sub_cancel (C (constantCoeff (τ f))) _).symm, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero z) z (by simp), add_zero]
theorem subst_const_add_var {f : T.R} {y : ℂ} {b} (h : τ f = C y + .X b) : exists_subst_hom_preserving_constant z τ f = C y + a b := by
  rw [subst_preserving_constant_add z τ h, subst_X (hasSubst_of_constantCoeff_zero z)]
end
abbrev height_estimate_of_quartic_duplication (τ : determinant_product_equations T) := exists_subst_hom_preserving_constant (constant_coeff_eq_zero_1 T.n) τ
theorem mixed_monomial_specialization (t : relation_witness_compatible m x I τ) : T.DifferentialTaylorMap x (m.z (I 0)) (fun b => m.z (I b.succ)) (height_estimate_of_quartic_duplication τ) :=
  ⟨fun f => (constant_coeff_subst_hom _ _ f).trans (t.1 f), (subst_const_add_var _ _ (t.2 0)).trans (add_zero _), fun b => subst_const_add_var _ _ (t.2 b.succ)⟩
theorem evaluation_mem_range (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (r : m.cartier_image_condition Alg_100 x) {f : T.R} (h : CompatibleRingLift V (τ f)) : height_estimate_of_quartic_duplication τ f ∈ (map (valuation_eval_hom_1 V)).range :=
  matrix_lift_unique _ τ f ▸ subst_mem_map_range valuation_eval_injective (constant_coeff_eq_zero_1 _) (mem_range_valuation_eval_map _) (local_section_valuation_estimate.2 ⟨h, coeff_mem_algebraic_numbers G c r f⟩)
theorem algebraic_coeff_of_algebraic_map (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (r : m.cartier_image_condition Alg_100 x) (f : T.R) (a) : coeff a (height_estimate_of_quartic_duplication τ f) ∈ Alg_100 := by
  have k : ∀ {σ : Type} {F : MvPowerSeries σ ℂ}, F ∈ (map (algebraMap Alg_100 ℂ)).range ↔ ∀ a, coeff a F ∈ Alg_100 :=
    mem_generated_algebra_iff_aeval.trans (forall_congr' fun _ => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩)
  exact k.1 (matrix_lift_unique _ τ f ▸ subst_mem_map_range Subtype.val_injective (constant_coeff_eq_zero_1 _) (fun b => k.2 (local_section_valuation_estimate.1 (mem_range_valuation_eval_map (V := V) _ b)).2)
    (k.2 (coeff_mem_algebraic_numbers G c r f))) a
theorem split_frame_of_ring_lift (pu : valuation_field_compatibility_1) (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (r : m.cartier_image_condition Alg_100 x) (l : Ari_100 m A) (h : ∀ f ∈ m.B V A, CompatibleRingLift V (height_estimate_of_quartic_duplication τ f)) :
    m.SplitInvariantFrame V A := let ⟨hp, K, π, s, d, g_of_lefschetz_and_symmetric_operators⟩ := G
  pu T m V K π s p hp d g_of_lefschetz_and_symmetric_operators A l.1 l.2.1 l.2.2 (.inr ⟨x, I, height_estimate_of_quartic_duplication τ, c.1, r, (evaluation_valuation_eq_one ⟨hp, K, π, s, d, g_of_lefschetz_and_symmetric_operators⟩ c).1, mixed_monomial_specialization c.2.2, h⟩)
theorem finite_set_bound_of_injective (pu : valuation_field_compatibility_1) (inj : ratio_data_of_finite_fiber_images) : split_invariant_frame_condition := by
  intro T m V p G x I τ c r E h
  obtain ⟨A, l, k⟩ := m.valuation_polynomial_estimate_of_field_hypotheses fun e : E => e.1
  obtain ⟨ι, _, γ, -, -, q⟩ := paired_frame_bound_of_det (m := m) le_rfl l.op
  let E' := {y | ∃ f ∈ E, ∃ g ∈ m.Γ, y = T.ρ g f}
  have L : Ari_100 m (RationalBoxApproximation m E') := ⟨(T.up A l.op).1 _ fun a t => ⟨l.le t, by
      rintro _ ⟨f, u, g, v, rfl⟩; exact (m.sum_smul_div_pow_mem.1 (l.trace_span_of_paired_scalars ⊤ v (mem_top_algebra (k ⟨f, u⟩)))).1 a t⟩, fun _ a => a.1, ⟨fun a t b => ⟨(b * a * b⁻¹).2, by
      rintro _ ⟨f, u, g, v, rfl⟩
      change T.ρ (b.1 * a.1 * b.1⁻¹) _ = _
      rw [rho_mul_apply, rho_mul_apply, show T.ρ a.1 (T.ρ b.1⁻¹ (T.ρ g f)) = _ from t.2 _ ⟨f, u, _, mul_mem (inv_mem b.2) v, (rho_mul_apply _ _ _).symm⟩, action_inv_apply]⟩⟩⟩
  refine ⟨_, L, split_frame_of_ring_lift pu G c r L fun f t => (local_section_valuation_estimate.1 (evaluation_mem_range G c r (compatible_lift_of_integral inj G c r ((Set.finite_range fun i : ι × E =>
    T.ρ (γ i.1) i.2.1).subset ?_) ?_ (m.sum_smul_div_pow_mem.1 t).1 (m.sum_smul_div_pow_mem.1 t).2))).1, fun f u a t => t.2 f ⟨f, u, 1, one_mem _, by simp⟩⟩ <;>
    rintro _ ⟨f, u, g, v, rfl⟩
  exacts [let ⟨i, e⟩ := (q f (k ⟨f, u⟩)).1 g v; ⟨(i, ⟨f, u⟩), e.symm⟩, h f u g v]
theorem local_sections_eq_near_of_eq (G : PairedRepresentationBounds m V p) (c : valuation_relation_condition m V x I τ) (r : m.cartier_image_condition Alg_100 x) (fx : ∀ f, T.ev x (Φ f) = T.ev x f) (h : ∀ i, CompatibleRingLift V (τ (Φ (m.z i)))) :
    ∃ (φ : Fin T.n → MvPowerSeries (Fin T.n) ℂ) (u u' : MvPowerSeries (Fin T.n) ℂ), (∀ b, constantCoeff (φ b) = 0 ∧ φ b ∈ (map (valuation_eval_hom_1 V)).range) ∧
      u ∈ (map (valuation_eval_hom_1 V)).range ∧ u' ∈ (map (valuation_eval_hom_1 V)).range ∧ u * u' = 1 ∧ constantCoeff u = 1 ∧
      (∀ j f, T.ideal_tuple_condition j f → height_estimate_of_quartic_duplication τ (Φ f) * u ^ j = subst φ (height_estimate_of_quartic_duplication τ f)) ∧ height_estimate_of_quartic_duplication τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) ∧
      ∀ b, height_estimate_of_quartic_duplication τ (Φ (m.z (I b.succ))) * u = C (T.ev x (m.z (I b.succ))) + φ b := by
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := mixed_monomial_specialization c.2.2
  have h_mem_1919 : ∀ i, (C (T.ev x (m.z i)) : MvPowerSeries (Fin T.n) ℂ) ∈ (map (valuation_eval_hom_1 V)).range := fun i => ⟨C ⟨⟨_, r i⟩, c.1.1 i⟩, map_C _ _⟩
  obtain ⟨h', a1, a2⟩ := exists_inverse_in_valuation_range (evaluation_mem_range G c r (h (I 0))) (by rw [t1, fx, (evaluation_valuation_eq_one G c).2])
  obtain ⟨u, map_partial_sum⟩ : ∃ u, u = C (T.ev x (m.z (I 0))) * h' := ⟨_, rfl⟩
  have quotient_valuation_subring : u ∈ (map (valuation_eval_hom_1 V)).range := map_partial_sum ▸ mul_mem (h_mem_1919 _) a1
  have u1 : constantCoeff u = 1 := by rw [map_partial_sum, map_mul, constantCoeff_C, ← fx, ← t1, ← map_mul, a2, map_one]
  obtain ⟨u', evr_100, blm_100⟩ := exists_inverse_in_valuation_range quotient_valuation_subring (by rw [u1, map_one])
  let σ := (Polynomial.eval₂AlgHom ((height_estimate_of_quartic_duplication τ).comp (Φ : T.R →ₐ[Alg_100] T.R)) u fun _ => Commute.all _ _).comp T.recursive_weight_bound
  have s1 : ∀ j f, T.ideal_tuple_condition j f → σ f = height_estimate_of_quartic_duplication τ (Φ f) * u ^ j := fun j f d =>
    (congrArg (Polynomial.eval₂ _ u) (weight_eq_monomial d)).trans (Polynomial.eval₂_monomial _ _)
  have s2 : ∀ f, constantCoeff (σ f) = T.ev x f := fun f => by
    rw [recursive_weight_coeff_sum f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [s1 j _ (recursive_coeff_mem_1 f j), map_mul, map_pow, u1, one_pow, mul_one, t1, fx]
  have z : ∀ b : Fin T.n, constantCoeff (σ (m.z (I b.succ)) - C (T.ev x (m.z (I b.succ)))) = 0 := fun b => by simp [s2]
  have e0 : height_estimate_of_quartic_duplication τ (Φ (m.z (I 0))) * u = C (T.ev x (m.z (I 0))) := by rw [map_partial_sum, mul_left_comm, a2, mul_one]
  obtain ⟨d, k, n⟩ := exists_nonvanishing_derivation_evaluation c
  refine ⟨_, u, u', fun b => ⟨z b, sub_mem (s1 1 _ (m.map_zeta_ratio_inv_action _) ▸ mul_mem (evaluation_mem_range G c r (h _)) (pow_mem quotient_valuation_subring 1)) (h_mem_1919 _)⟩, quotient_valuation_subring, evr_100, blm_100, u1,
    fun j f t => (s1 j f t).symm.trans ((power_series_lift_comparison G k n σ (exists_subst_hom_preserving_constant z (height_estimate_of_quartic_duplication τ)) s2 (fun f => (constant_coeff_subst_hom _ _ f).trans (t1 f)) (Fin.cases ?_ fun b => ?_) f).trans
      (matrix_lift_unique _ _ f)), e0, fun b => by rw [add_sub_cancel, s1 1 _ (m.map_zeta_ratio_inv_action _), pow_one]⟩
  · rw [s1 1 _ (m.map_zeta_ratio_inv_action _), pow_one, e0, subst_preserving_constant_add z _ (t2.trans (add_zero _).symm), ← substAlgHom_apply (hasSubst_of_constantCoeff_zero z),
      map_zero, add_zero]
  · rw [subst_const_add_var z _ (matrix_submodule_bound_combined b), add_sub_cancel]

end finite_scale_index.ValuationLinearAlgebra.P
