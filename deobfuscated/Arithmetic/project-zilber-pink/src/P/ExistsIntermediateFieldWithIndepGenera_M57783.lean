import P.DifferentialHeightData_M88368
import P.ExistsBoundAfterMatrixMap_M24552
import P.FiniteTypeCountableFibreRelations_M23698
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {A Δ : Subgroup T.G} {x y : T.X} {I : FiniteRelationWitnesses m} {τ : determinant_product_equations T} {f : T.R}
  {η : T.G} {t : ℂˣ}
theorem eval_mem_of_generators_mem (h : m.WittCoordinateLift V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.mem_valuation_subring_of_is_integral (T.ev x : T.R →+* ℂ) V (m.eval_mem_of_generators_mem_1 h.1) (m.sum_smul_div_pow_mem.1 a).2
theorem exists_common_valuation_denominator (h : m.WittCoordinateLift V x) : ∃ P : Ideal (m.A V ⊤), P.IsPrime ∧ m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ P ∧ ∀ a, a ∈ P ↔ V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨P, a, b⟩ := exists_balanced_affine_rescaling ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun a => m.eval_mem_of_generators_mem_1 h.1 a a.2
  refine ⟨P, a, Ideal.span_le.2 fun a ⟨c, u, e⟩ => (b a).2 ?_, b⟩
  change V.valuation (T.ev x a.1) < 1
  rw [e, AlgHom.commutes]
  exact u
theorem exists_smul_projective_repr (h : m.WittCoordinateLift V x) (v : V.valuation t.1 = 1) : m.WittCoordinateLift V (t • x) := ⟨fun i => by
  rw [show T.ev (t • x) (m.z i) = _ from m.map_zeta_ratio_inv_action i t x]
  exact mul_mem (pow_mem ((V.valuation_le_one_iff _).1 v.le) _) (h.1 i), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.monomial_degree_condition c t x)).trans (by
    rw [map_mul, map_pow, v, one_pow, one_mul]; exact k.2)⟩⟩
theorem mem_of_iterate_smul_relation (K : preserves_product_and_polynomial m V Δ) (h : m.WittCoordinateLift V x) (u : η ∈ Δ) (v : V.valuation t.1 = 1) : m.WittCoordinateLift V (t • η • x) := exists_smul_projective_repr (((K η u).1.2 x).2 h) v
theorem padic_polynomial_condition_action (h : padic_matrix_polynomial_condition V Δ x f) (u : η ∈ Δ) : padic_matrix_polynomial_condition V Δ x (T.ρ η f) := fun g k t v => by
  rw [eval_action, T.adjoint_commutator_estimate, ← mul_smul η⁻¹]; exact h _ (mul_mem (inv_mem u) k) t v
theorem transfer_bounds_mem_top (G : PairedRepresentationBounds m V p) (c : m.κ →₀ ℕ) (I : FiniteRelationWitnesses m) : transfer_derivation_bounds m c I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ =>
  mul_mem (m.mem_submonoid_of_conjugate_period_lattice V c) (mul_mem (m.coordinate_mem_of_irreducible_chart V _) (m.subspace_le_top_image (h.2.gen.1 I)))
theorem compatible_lift_of_mem_algebra {σ : Type} (τ : T.R →ₐ[Alg_100] MvPowerSeries σ ℂ) (h : ∀ i, CompatibleRingLift V (τ (m.z i))) (a : f ∈ m.A V ⊤) : CompatibleRingLift V (τ f) :=
  (mem_series_subring_iff_coeff_mem (S := V.toSubring)).1 (m.generated_subring_le (S := (coordinate_subspace σ V.toSubring).comap (τ : T.R →+* MvPowerSeries σ ℂ))
    (fun c k => show τ _ ∈ coordinate_subspace σ _ from τ.commutes c ▸ constant_mem_coordinate_subspace k) (fun i => show τ _ ∈ coordinate_subspace σ _ from mem_series_subring_iff_coeff_mem.2 (h i)) a)
theorem exists_intermediate_field_with_indep_generators (h : m.cartier_image_condition Alg_100 x) (f : T.R) : T.ev x f ∈ Alg_100 := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ Alg_100 := m.generated_subring_le (S := Alg_100.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ Alg_100 from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral Alg_100 (T.ev x f) := (m.is_integral_over_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict Alg_100 fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)

theorem aeval_preserves_congruence (exists_subst_hom_preserving_constant : parabolic_automorphism_condition) (G : PairedRepresentationBounds m V p) (k : valuation_relation_condition m V x I τ) (σ : determinant_product_equations T) (c0 : ∀ f, constantCoeff (σ f) = T.ev x f)
    (i : ∀ b, CompatibleRingLift V (σ (m.z (I b)))) (f : T.R) : (CompatibleRingLift V (τ f) → CompatibleRingLift V (σ f)) ∧
      ((∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → ∀ b, V.valuation (coeff (.single b 1) (σ f)) < 1) := by
  obtain ⟨c, hc, u⟩ := k.2.1
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by rw [map_sub, c0, constantCoeff_C, sub_self]
  have i' : ∀ b, CompatibleRingLift V (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) := fun b =>
    (mem_series_subring_iff_coeff_mem (S := V.toSubring)).1 (sub_mem (mem_series_subring_iff_coeff_mem.2 (i b)) (constant_mem_coordinate_subspace (k.1.1 _)))
  rw [exists_subst_hom_preserving_constant T m V p G c hc x I τ (fun e => by simp [e] at u) k.2.2 _ σ c0 f]
  refine ⟨coeff_subst_mem_subring V.toSubring z i', fun h b => ?_⟩
  rw [linear_coeff_subst z]
  exact V.valuation.map_sum_lt one_ne_zero fun a _ => submatrix_rows_mul_1 V (h a) (i' a _)
theorem scalar_of_preserves_annihilator (c0 : ∀ f, constantCoeff (τ f) = T.ev (t • x) f) : ∃ σ : determinant_product_equations T, (∀ f, constantCoeff (σ f) = T.ev x f) ∧
    ∀ j f, T.ideal_tuple_condition j f → σ f = τ f * C (t⁻¹.1 ^ j) := by
  refine ⟨(Polynomial.eval₂AlgHom τ (C t⁻¹.1) fun _ => .all _ _).comp T.recursive_weight_bound, fun f => ?_, fun j f h => ?_⟩
  · refine (Polynomial.hom_eval₂ (T.recursive_weight_bound f) (τ : T.R →+* ZeroFreePolydisc T ℂ) constantCoeff _).trans ?_
    rw [show constantCoeff.comp (τ : T.R →+* ZeroFreePolydisc T ℂ) = (T.ev (t • x) : T.R →+* ℂ) from RingHom.ext c0, constantCoeff_C, eval_weight_polynomial, inv_smul_smul]
  · change (T.recursive_weight_bound f).eval₂ (τ : T.R →+* ZeroFreePolydisc T ℂ) _ = _
    rw [weight_eq_monomial h, Polynomial.eval₂_monomial, map_pow]; rfl
theorem trdeg_of_independent_coordinate_polynomials (G : PairedRepresentationBounds m V p) (a : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (hA : ψ f ∈ O)
    (hs : ∀ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤, O.valuation (ψ a.1) < 1) (h : ∀ b : m.A V ⊤, (∀ (L : Type) [Field L] (ψ : T.R →+* L) (O : ValuationSubring L),
      (∀ g ∈ m.Γ, O.valuation (ψ (T.ρ g f)) < 1) → O.valuation (ψ b.1) < 1) → b ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) : O.valuation (ψ f) < 1 := by
  obtain ⟨_, _, _, _, -, G⟩ := G
  obtain ⟨w, u⟩ := G.pow_dvd_of_mem_sup_span
  obtain ⟨ι, _, g, ⟨i, e⟩, k⟩ := m.norm (Polynomial.X - Polynomial.C f)
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at e k
  refine valuation_root_lt_one ψ O (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C ((T.ρ (g i) : T.R →+* T.R) f)) ?_ hA
    fun n l => hs ⟨_, G.pow_mul_mem_of_span_mul_le u (k n) (coeff_prod_sub_mem_subring (w.toSubring.comap T.ι) (fun i => u.int (m.is_integral_group_action (g i).2 (m.sum_smul_div_pow_mem.1 a).2)) n)⟩
      (h _ fun L _ ψ O s => valuation_prod_coeff_lt_one ψ O (fun i => s _ (g i).2) (by simpa using l))
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e]; simp)]

end finite_scale_index.ValuationLinearAlgebra.ExtensionValuation_1
