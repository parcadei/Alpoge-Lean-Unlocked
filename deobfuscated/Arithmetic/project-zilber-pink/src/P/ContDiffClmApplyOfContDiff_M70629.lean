import P.ExistsBoundedIntegralRealization_M37310
import P.AnalyticParametrization_M78877
import P.DifferentialGeneratingSystem_M06210
import P.LocalizationRelationOfWeightedSumEqZer_M00373
import P.IntegralOutsideFinitelyManyPrimes_M41695

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators MvPolynomial Set PolynomialMethods.K
open scoped Classical
def orbit_vanishing_of_bounded_words (F : ℕ → ℕ) : Prop := differential_certificate_induction fun T m R => ∀ (E : Set T.G) x, m.cartier_image_condition Alg_100 x → 1 ∈ E → (∀ g ∈ E, g⁻¹ ∈ E ∧ IndependentResidueFamily m R m g) →
  m.Γ ≤ .closure (E ∩ m.Γ) → ∀ j ≤ R, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → ∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0
theorem orbit_vanishing_of_bounded_words.mono : J.MonotoneSubadditiveFunctional orbit_vanishing_of_bounded_words := fun _ _ l h T m R a E x b c d e j u f v t z =>
  h T m R a E x b c d e j u f v t fun w s => z w (s.trans (l R))
namespace special_linear_polynomial_differential_condition
theorem adic_lifting_of_orthogonality {G α : Type} [Group G] {E : Set G} (auxiliary_polynomial_substitution_1 : ∀ g ∈ E, g⁻¹ ∈ E) (φ : G → α) (h : ∀ a b s, φ a = φ b → φ (a * s) = φ (b * s))
    (Z : Finset α) (z : ∀ g ∈ Subgroup.closure E, φ g ∈ Z) {g} (u : g ∈ Subgroup.closure E) :
    ∃ t : List G, t.length ≤ Z.card ∧ (∀ s ∈ t, s ∈ E) ∧ φ g = φ t.prod := by
  obtain ⟨i, l, e⟩ := trace_span_of_paired_scalars (f := fun i => {a ∈ (Z : Set α) | ¬ ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ a = φ t.prod}) (c := Z.card)
    (fun i a u => ⟨u.1, fun ⟨t, p, q⟩ => u.2 ⟨t, p.trans i.le_succ, q⟩⟩) (Z.finite_toSet.subset (sep_subset _ _))
    ((ncard_le_ncard (sep_subset _ _) Z.finite_toSet).trans (ncard_coe_finset Z).le)
  have k : ∀ a ∈ Subgroup.closure E, ∀ s ∈ E, (∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ a = φ t.prod) →
      ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ (a * s) = φ t.prod := fun a m s n ⟨t, p, q, r⟩ => by_contra fun o =>
    (e ⟨z _ (mul_mem m (Subgroup.subset_closure n)), o⟩).2 ⟨t ++ [s], by simpa using p, List.forall_mem_append.2 ⟨q, by simpa using n⟩,
      by simpa using h _ _ s r⟩
  refine Exists.imp (fun t => And.imp_left (le_trans · l)) ?_
  induction u using Subgroup.closure_induction_right with
  | one => exact ⟨[], i.zero_le, by simp, rfl⟩
  | mul_right a m s n p => exact k a m s n p
  | mul_inv_cancel a m s n p => exact k a m _ (auxiliary_polynomial_substitution_1 s n) p
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) {E : Set T.G} {g : T.G} {R : ℕ}
theorem ev_aeval (x : T.X) (P : MvPolynomial m.κ Alg_100) : aeval (smul_mixed_monomial_inl m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ P).symm
theorem aeval_mem_fixed_ring (P : MvPolynomial m.κ Alg_100) : aeval m.z P ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval Alg_100 m.z).ge ⟨P, rfl⟩)
theorem exists_polynomial_aeval_eq {f} (h : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) : ∃ P : MvPolynomial m.κ Alg_100, aeval m.z P = f :=
  (Algebra.adjoin_range_eq_range_aeval Alg_100 m.z).le ((m.full f).1 h)
theorem mixed_monomial_invariant (h : g ∈ m.Γ) (x : T.X) : smul_mixed_monomial_inl m (g • x) = smul_mixed_monomial_inl m x := funext fun i =>
  (congrArg (T.ev (g • x)) (m.mem_subgroup_space_of_mem_top i g h)).symm.trans (T.eval_smul_transform g _ x)
theorem eval_smul_action (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [eval_action, inv_inv]
theorem hypersurface_bound_of_jacobian (x : T.X) (f : T.R) : IsAlgebraic (Algebra.adjoin Alg_100 (range (smul_mixed_monomial_inl m x))) (T.ev x f) :=
  ((m.is_integral_over_top f).map_of_comp_eq (T := Algebra.adjoin Alg_100 (range (smul_mixed_monomial_inl m x))) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict
    (Algebra.adjoin Alg_100 (range (smul_mixed_monomial_inl m x))) fun a => m.generated_subring_le (S := (Algebra.adjoin Alg_100 (range (smul_mixed_monomial_inl m x))).toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Algebra.adjoin Alg_100 _ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
      (fun i => Algebra.subset_adjoin (R := Alg_100) ⟨i, rfl⟩) a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic
variable (E) in
def ValuationPullbackBounds (w y : m.κ → ℂ) : Prop := ∃ g ∈ E, ∃ a : T.X, w = smul_mixed_monomial_inl m a ∧ y = smul_mixed_monomial_inl m (g • a)
theorem valuation_pullback_refl (o : 1 ∈ E) (a : T.X) : ValuationPullbackBounds m E (smul_mixed_monomial_inl m a) (smul_mixed_monomial_inl m a) := ⟨1, o, a, rfl, by rw [one_smul]⟩
theorem homogeneous_triple_comparison (o : 1 ∈ E) : InvariantPolynomialCorrespondence Alg_100 (ValuationPullbackBounds m E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact valuation_pullback_refl m o _
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact minor_rank_le_of_integral fun i => (T.eval_smul_transform g (m.z i) a).subst (hypersurface_bound_of_jacobian m (g • a) _)
  · rintro w _ ⟨g, -, a, rfl, -⟩ s z
    obtain ⟨c, u, n⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨a, rfl⟩).1
    obtain ⟨b, rfl⟩ := (m.homogeneous_system_of_integral_extension w).2 ⟨⟨c, u, fun i t e => n i t ((aeval_X _ i).symm.trans (s _ ((aeval_X _ i).trans e)))⟩, fun P e => z P (by
      rintro _ ⟨-, -, b, rfl, -⟩
      rw [ev_aeval, e, map_zero])⟩
    exact valuation_pullback_refl m o b
  rintro S _ _ h c u ⟨g, e, a, rfl, rfl⟩ z
  obtain ⟨ι, _, γ, ⟨i, q⟩, fx⟩ := m.norm (.X - .C (T.ρ g⁻¹ (aeval m.z h)))
  choose Q hQ using fun n => exists_polynomial_aeval_eq m (fx n)
  have k : (∏ i, (Polynomial.X - Polynomial.C (T.ρ g⁻¹ (aeval m.z h))).map (T.ρ (γ i) : T.R →+* T.R)).map (T.ev a : T.R →+* ℂ) =
      Polynomial.X ^ Fintype.card ι := Polynomial.ext fun n => by
    have ce : ∀ w : m.κ → ℂ, aeval w (if n = Fintype.card ι then 1 else 0 : MvPolynomial m.κ Alg_100) = (Polynomial.X ^ Fintype.card ι).coeff n :=
      fun w => by rw [Polynomial.coeff_X_pow]; split_ifs; exacts [map_one _, map_zero _]
    have := c.2 (Q n - if n = Fintype.card ι then 1 else 0) fun w t => by
      obtain ⟨-, -, b, rfl, -⟩ := u w t
      have v : ∀ i, T.ev b (T.ρ (γ i) (T.ρ g⁻¹ (aeval m.z h))) = 0 := fun i => by
        rw [eval_action, eval_smul_action, ← ev_aeval]
        exact z _ t _ ⟨g, e, _, (mixed_monomial_invariant m (inv_mem (γ i).2) b).symm, rfl⟩
      rw [map_sub, ce, ev_aeval, hQ, sub_eq_zero]
      refine (Polynomial.coeff_map (T.ev b : T.R →+* ℂ) n).symm.trans (congrArg (Polynomial.coeff · n) ?_)
      rw [Polynomial.map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i _ => by simpa using v i
    rw [map_sub, ce, ev_aeval, hQ, sub_eq_zero] at this
    exact (Polynomial.coeff_map _ n).trans this
  replace k := congrArg (Polynomial.eval (T.ev a (T.ρ g⁻¹ (aeval m.z h)))) k
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [q]; simp), Polynomial.eval_pow,
    Polynomial.eval_X, eval_smul_action, ← ev_aeval] at k
  exact by_contra fun n => pow_ne_zero _ n k.symm
theorem con_101 (b : 0 < R) (c : Fintype.card m.κ ≤ R) (auxiliary_polynomial_substitution_1 : ∀ g ∈ E, g⁻¹ ∈ E) (l : m.Γ ≤ .closure (E ∩ m.Γ)) (s : IndependentResidueFamily m R m g) {a a' : T.X}
    (e : smul_mixed_monomial_inl m a = smul_mixed_monomial_inl m a') : ∃ t : List T.G, t.length ≤ R ^ R ∧ (∀ s ∈ t, s ∈ E) ∧ smul_mixed_monomial_inl m (g • a') = smul_mixed_monomial_inl m (g • t.prod • a) := by
  obtain ⟨γ, u, rfl⟩ := m.sep _ m.op.1 le_rfl a a' fun f h => by
    obtain ⟨P, rfl⟩ := exists_polynomial_aeval_eq m h
    exact (ev_aeval m a' P).symm.trans (e ▸ ev_aeval m a P)
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data using s
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := adic_lifting_of_orthogonality (E := E ∩ m.Γ) (fun g h => ⟨auxiliary_polynomial_substitution_1 g h.1, inv_mem h.2⟩) (fun γ j => T.ρ γ⁻¹ (T.ρ g⁻¹ (m.z j)))
    (fun a b s h => funext fun j => by rw [mul_inv_rev, mul_inv_rev, rho_mul_apply s⁻¹, rho_mul_apply s⁻¹]; exact congrArg _ (congrFun h j))
    (Fintype.piFinset fun j => (Q j).roots.toFinset) (fun γ h => Fintype.mem_piFinset.2 fun j => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (bracket_quadratic_form_le j).ne_zero).2 (by
        have : (Q j).map (T.ρ γ⁻¹ : T.R →+* T.R) = Q j := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (by
          obtain ⟨P, -, p⟩ := eva_104 j i
          rw [p]
          exact aeval_mem_fixed_ring m P _ (inv_mem ((Subgroup.closure_le _).2 inter_subset_right h)))
        rw [← this]
        exact (Polynomial.eval_map ..).trans ((Polynomial.eval₂_hom _ _).trans (by rw [definable_exists_finite_coefficient_data, map_zero]))))) (l u)
  refine ⟨t, t1.trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ R fun j _ => (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (definable_formula_exists_arrays j))).trans (Nat.pow_le_pow_right b c))), fun s h => (t2 s h).1, funext fun j => ?_⟩
  have := congrArg (T.ev a) (congrFun matrix_submodule_bound_combined j)
  rwa [eval_smul_action, eval_smul_action, eval_smul_action, eval_smul_action] at this
theorem value_direct_sum_ge_log_card (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (finite_closure_of_mul_sub_mul : number_field_valuation_condition_21) {F : ℕ → ℕ} (G : GradedFractionGenerators F) (transfer_invariant_valuation_predicate : graded_vanishing_filtration_bound_1 F) : orbit_vanishing_of_bounded_words (mem_succ_of_bounded_iteration (derivation_finset_prod (mem_succ_of_bounded_iteration F))) := by
  intro T m R a E x r o s l j differential_matrix_identity_1 f fx dg z g u
  have : Countable Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ Alg_100) => mem_algebraicClosure_iff.1 a).to_subtype
  have b := a.1
  have RingOperationFiltration := J.id_le_prime_power_window G R
  have G' := J.graded_generators_derivation_prod (J.graded_generators_iterate G)
  obtain ⟨P, rfl⟩ := exists_polynomial_aeval_eq m fx
  rw [IntegralValuations.aeval_eq_aeval_homogeneous_component m j P dg] at z ⊢
  have n1 : ScaleDominates (product_coordinate_model_of_automorphic_norm G' b) (F R) 1 := ⟨(J.le_iteration_bound G R).trans (J.le_derivation_finset_prod (J.graded_generators_iterate G) R)⟩
  have power_growth_estimate_of_le_pow : ScaleDominates (product_coordinate_model_of_automorphic_norm G' b) ((A 70)^[F R + 1] (F R + 1)) 3 := ⟨(((J.graded_generators_iterate G).mono.le_iterate_of_le (fun R => generated_subring_le G (by decide) R) _ _).trans
    (J.iterate_le_succ_level (J.graded_generators_iterate G) (J.id_le_prime_power_window (J.graded_generators_iterate G) _) _)).trans ((G'.mono (o097893 (product_coordinate_model_of_automorphic_norm G' b) _ 2)).trans ((product_coordinate_model_of_automorphic_norm G' b).resolution_step_of_smooth 2).ge)⟩
  refine (ev_aeval m _ _).symm.trans ((torsion_vanishing_of_degree_bound eval_eq_zero_of_mapped_theta_vanishing finite_closure_of_mul_sub_mul (homogeneous_triple_comparison m o) (B := fun ρ => {w | ∃ t : List T.G, t.length ≤ ρ * (R ^ R + 1) ∧ (∀ s ∈ t, s ∈ E) ∧
    w = smul_mixed_monomial_inl m (t.prod • x)}) (O := {smul_mixed_monomial_inl m (g • x)}) ?_ ?_ ⟨_, [], Nat.zero_le _, by simp, rfl⟩ (R := F R + 1) (b.trans (by omega))
    (a.2.1.trans_lt (by omega)) (K.P.expression_bound_condition_mono (R := F R) ?_ (Nat.le_succ _)) le_rfl rfl).2 _
      ((homogeneousComponent_isHomogeneous j P).totalDegree_le.trans (by omega)) ?_)
  · rintro ρ _ ⟨t, t1, t2, rfl⟩
    refine ⟨valuation_pullback_refl m o _, ⟨fun i => ⟨_, mem_algebraicClosure_iff.2 ((eval_smul_action _ x _).subst (PadicComplexRealization.is_algebraic_eval_of_cartier_image r _))⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, h, a', e, rfl⟩
    obtain ⟨t', p1, p2, projection_eq_of_bracket_eq_zero⟩ := con_101 m (K.P.exists_rescaled_parameter_bounds b) a.2.1 (fun g h => (s g h).1) l (s g h).2 e
    refine ⟨g :: (t' ++ t), by rw [List.length_cons, List.length_append, add_one_mul]; omega,
      List.forall_mem_cons.2 ⟨h, List.forall_mem_append.2 ⟨p2, t2⟩⟩, by rw [projection_eq_of_bracket_eq_zero, List.prod_cons, List.prod_append, mul_smul, mul_smul]⟩
  · rintro Y st ρ _ ⟨t, -, t2, rfl⟩ y _ rfl
    have : ∀ g ∈ Subgroup.closure E, smul_mixed_monomial_inl m (g • t.prod • x) ∈ Y := fun g u => by
      induction u using Subgroup.closure_induction_left with
      | one => rwa [one_smul]
      | mul_left g h g' _ p => exact st _ p _ ⟨g, h, _, rfl, by rw [mul_smul]⟩
      | inv_mul_cancel g h g' _ p => exact st _ p _ ⟨_, (s g h).1, _, rfl, by rw [mul_smul]⟩
    simpa [mul_smul] using this _ (mul_mem u (inv_mem (list_prod_mem fun s h => Subgroup.subset_closure (t2 s h))))
  · rintro _ ⟨_, _⟩ _ p e ⟨g, h, y, rfl, rfl⟩
    obtain ⟨y', rfl⟩ := transfer_invariant_valuation_predicate T m R a m.κ _ a.2.1 (s g h).2 _ _ _ p e ⟨y, Prod.ext rfl (funext fun i => eval_smul_action g y _)⟩
    exact ⟨g, h, y', rfl, funext fun i => eval_smul_action g y' _⟩
  rintro _ ⟨t, t1, t2, rfl⟩
  exact (ev_aeval m _ _).trans (z t (t1.trans (o097893 (product_coordinate_model_of_automorphic_norm G' b) _ 99)) t2)

end special_linear_polynomial_differential_condition
end PolynomialMethods.M
