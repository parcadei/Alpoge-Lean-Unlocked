import P.ExistsMultipleOfEigenvalueMem_M42472
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_base
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation MvPolynomial
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : RingExtensionWithParameters p W m}
theorem exists_span_pow_le_span (h : comm_ring_condition p O) (q : (differential_lie_comparison_reindex p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ c, a ∣ (p : O) ^ c := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt (eq_zero_of_forall_pow_dvd h) n)
  clear n
  induction i generalizing a with
  | zero => exact absurd (by simp) hi
  | succ i ih =>
    by_cases k : (p : O) ∣ a
    · obtain ⟨b, rfl⟩ := k
      exact (ih fun u => hi (pow_succ' (p : O) i ▸ mul_dvd_mul_left _ u)).elim fun c u => ⟨c + 1, pow_succ' (p : O) c ▸ mul_dvd_mul_left _ u⟩
    · exact ⟨0, (is_unit_of_not_dvd h q k).dvd⟩
variable (w : FourierJacobiConditions p W)
include w
theorem exists_parabolic_prime_lift (eval_sum_smul_basis : mv_polynomial_integrality) (un : theta_integrality_condition) {φ} (o : action_order_condition p φ φ (RingHom.id O)) (z : U.S →+* O) {ι : Type} (V : ι → RingExtensionWithParameters p W m)
    (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, SurjectiveParabolicLieEndomorphism U (V i) (π i) ∧ ∃ Q : Ideal (V i).S, Q.IsPrime ∧ Q.comap (π i) = (differential_lie_comparison_reindex p O).comap z) (s : Finset ι) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (j : O →+* T), action_order_condition p φ ψ j ∧ ∀ i ∈ s, ∃ y : (V i).S →+* T, y.comp (π i) = j.comp z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, _, φ, _, o, by simp⟩
  | insert i s _ ih =>
    obtain ⟨T, _, ψ, j, a, b⟩ := ih
    obtain ⟨c, Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := h i
    obtain ⟨T', _, χ, k, y, d, f, -⟩ := un.1 p _ _ T (π i) w.1 (V i).pad ((eval_sum_smul_basis p W m U w).1 _ _ c) ψ (j.comp z) Q a.self bracket_quadratic_form_le (definable_formula_exists_arrays.trans
      (le_antisymm (fun _ u => finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence j u) fun r u => mem_span_singleton.2 (o.exists_nsmul_mem_lattice_span a _ (mem_span_singleton.1 u))))
    exact ⟨T', _, χ, _, a.comp d, (Finset.forall_mem_insert _ _ _).2 ⟨⟨y, f⟩, fun l u => (b l u).elim fun v e =>
      ⟨k.comp v, by rw [RingHom.comp_assoc, e, RingHom.comp_assoc]⟩⟩⟩
theorem analytic_matrix_lift_unique (f670928 : mv_polynomial_integrality_condition_1) (cl : irreducibility_polynomial_measure_condition) {t : Fin m → R}
    (exists_unique_adic_variable_lift : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ differential_lie_comparison_reindex p R, f.Etale ∧ ∀ i, f (X i) = mk _ (t i))
    (un : ∀ x x' : R →+* W, dist_le_of_observable_family_close (differential_lie_comparison_reindex p W) x x' → (∀ i, x' (t i) = x (t i)) → x' = x) {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i) {κ : Type}
    (y : U.S →+* O) (pa : comm_ring_condition p O) (q : (differential_lie_comparison_reindex p O).IsMaximal) (v : κ → O) (𝒪 : (R →+* W) → (κ → W) → Prop) (i : ℕ)
    (h : ∀ f : MvPolynomial (R ⊕ κ) W, (∀ ξ o, 𝒪 ξ o → (p : W) ^ i ∣ eval (Sum.elim ξ o) f) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ U.S)
    (hF : ∀ z ∈ U.FilteredRationalSection, ∀ o, 𝒪 (z.comp x) o → (p : W) ^ i ∣ F.eval₂ z o) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := exists_unique_adic_variable_lift
  obtain ⟨n, a, b, e1, e2⟩ := f670928 _ _ f f1
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := differential_lie_comparison_reindex p R)).comp_left a
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := differential_lie_comparison_reindex p R)).comp_left b
  have ev : ∀ {A : Type} [CommRing A] (z : U.S →+* A) (ξ : R →+* A) o, ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F).eval₂ z
      (Sum.elim ξ o) = (∑ l, z (x (a l)) * ξ (b l)) ^ i * F.eval₂ z o := fun z ξ o => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ) O y (Sum.elim (y.comp x) v) {o | ∃ ξ o', 𝒪 ξ o' ∧ o = (ξ ∘ t, Sum.elim ξ o')} i q (fun g u => by
    have := h (rename (Sum.elim (Sum.inl ∘ t) id) g) fun ξ o r => by
      rw [eval_rename, show Sum.elim ξ o ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (ξ ∘ t) (Sum.elim ξ o) from funext (by rintro (_ | _) <;> rfl)]
      exact u (ξ ∘ t, Sum.elim ξ o) ⟨ξ, o, r, rfl⟩
    rwa [eval₂_rename, show Sum.elim (y.comp x) v ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (y ∘ U.t) (Sum.elim (y.comp x) v) from
      funext (by rintro (l | _); exacts [congrArg y (k l), rfl])] at this)
    ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F) (by
      rintro _ ⟨ξ, o, r, rfl⟩ z s c
      have c : ∀ l, z (x (t l)) = ξ (t l) := fun l => (congrArg z (k l)).trans (congrFun c l)
      rw [ev]
      by_cases d : (p : W) ∣ ∑ l, z (x (a l)) * ξ (b l)
      · exact (pow_dvd_pow_of_dvd d i).mul_right _
      obtain rfl := un ξ (z.comp x) (fun g => (w.2.2.1.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (by
        simpa using e2 _ (map_mod_principal (z.comp x)) (map_mod_principal ξ) (ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [f2, c]) (mk _ g)))).resolve_left
          fun u => d (mem_span_singleton.1 u)) c
      exact (hF z s o r).mul_left _)
  rw [ev] at this
  exact ((is_unit_of_congruent pa.2 isUnit_one (by simpa using prime_dvd_map (y.comp x) (conjugate_period_lattice_of_compatible_1.1 (by simpa using e1 : mk _ (∑ l, a l * b l) = mk _ 1)))).pow
    i).dvd_mul_left.1 this
end

variable {p : ℕ} {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : OrthogonalParitySystem e (3 * M)}
  {κ : transform_compatible D.n (EventuallyRingHom p)}
theorem prime_pow_dvd_value {E₀} (r : ArithmeticProjectorData e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) {j : e.W →+* O} {x x' Γ} (h : subspace_weight e N a a' κ j x x' Γ)
    (i : ℕ) (f) (k : ∀ ξ coordinate_values Γ', parity_transform N a' κ ξ coordinate_values Γ' → (p : e.W) ^ i ∣ val e a a' (.id _) ξ coordinate_values Γ' f) : (p : O) ^ i ∣ val e a a' j x x' Γ f :=
  h i f fun α y _ _ _ o t => by
    obtain ⟨-, ξ, coordinate_values, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := exists_indicator_witnesses r c m m' o t
    have := pow_dvd_of_integral_evaluations e.ι (k ξ coordinate_values _ ⟨α, y, o, t⟩)
    rwa [val_map_ring_hom, RingHom.comp_id] at this
theorem subspace_weight_id {ξ coordinate_values Γ} (h : parity_transform N a' κ ξ coordinate_values Γ) : subspace_weight e N a a' κ (.id _) ξ coordinate_values Γ := fun i f k => h.elim fun α h => h.elim fun y h =>
  dvd_of_embedding_dvd _ (by rw [val_map_ring_hom, map_pow, map_natCast]; exact k α y _ _ _ h.1 h.2)
theorem hom_ext_of_coordinate_eq (w : automorphic_norm_condition_1) (m : a ∈ e.𝒜 _) (x x' : a.R →+* e.W) (h : dist_le_of_observable_family_close (differential_lie_comparison_reindex p e.W) x x') (k : ∀ i, x' (a.t i) = x (a.t i)) : x' = x :=
  (MonotoneOrbitBounds.exists_lift_of_mem e m).elim fun _ l => ((MonotoneOrbitBounds.affine_relations_of_lift e m l).exists_unique_adic_variable_lift _ _ (exists_nonarchimedean_approximation w e.toLoc).2.1.2 (Ideal.mem_span_singleton_self _) x _
    fun i => MonotoneOrbitBounds.analytic_matrix_bounds_refl x (a.t i)).unique ⟨h, k⟩ ⟨MonotoneOrbitBounds.analytic_matrix_bounds_refl x, fun _ => rfl⟩
def polynomial_coefficient_condition_1 : Prop := uniform_matrix_algebra_condition fun {_ _ p _} e _ => padic_specialization_property e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, comm_ring_condition p O →
  (differential_lie_comparison_reindex p O).IsMaximal → subspace_weight e N a a' κ j x x' Γ → IntegralFieldRealization e a' j x'
theorem ring_condition_of_finite_family (w : automorphic_norm_condition_1) (f670928 : mv_polynomial_integrality_condition_1) (cl : irreducibility_polynomial_measure_condition) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (nb : mul_pair_matrix_eq_mul_single) (definable_coordinate_bounds : finite_family_index_3) : polynomial_coefficient_condition_1 := predicate_modus_ponens nb <| predicate_modus_ponens definable_coordinate_bounds <|
    determinant_equations_of_extension fun D _ p _ e _ h3 _ ⟨E₀, definable_coordinate_bounds⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have exists_nonarchimedean_approximation := exists_nonarchimedean_approximation w e.toLoc
  obtain ⟨B, _, i, y, evr_100, blm_100, def_100, par_102⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ prod_vars_is_homogeneous ⟨a'.aeval_mem_span_of_quotient_span, a'.tendsto_of_completion_fixed⟩ (etale_reduction_of_etale_coordinates a'.exists_unique_adic_variable_lift)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => exists_nonarchimedean_approximation.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : weighted_degree e := ⟨B, i.comp C, fun l => i (X l), evr_100, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨map_zeta_ratio_inv_action, rfl⟩, -⟩ := par_102 O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun map_zeta_ratio_inv_action _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := exists_unit_of_maximal_ideal exists_nonarchimedean_approximation eval_sum_smul_basis U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using analytic_matrix_lift_unique exists_nonarchimedean_approximation f670928 cl a'.exists_unique_adic_variable_lift (hom_ext_of_coordinate_eq w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun def_100 (X l)) z pa q Empty.elim
    (fun coordinate_values _ => ∃ ξ Γ', parity_transform (a := a) N a' κ ξ coordinate_values Γ') 1 (fun f k => by
      have := prime_pow_dvd_value definable_coordinate_bounds c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ coordinate_values Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k coordinate_values _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v exists_nonarchimedean_approximation.2.1.2 (is_unit_of_not_dvd exists_nonarchimedean_approximation.2.1 exists_nonarchimedean_approximation.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.sec_103 v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.sec_103 z') g).symm
def coordinate_degree_condition : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => padic_specialization_property e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ κ₂ ∈ exists_subgroup_matrix_decomposition D p 3,
  ∀ (U : weighted_degree e) x x₂ Γ, IsQuasiperiodicLift a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.FilteredRationalSection, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → parity_transform N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    subspace_weight e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem exists_bounded_homogeneous_matrix (exists_valuation_comparison_family : valuation_polynomial_condition_4) (on : number_field_mv_polynomial_condition) : coordinate_degree_condition := predicate_modus_ponens exists_valuation_comparison_family <| predicate_modus_ponens on <|
    determinant_equations_of_extension fun D C p _ e _ h3 _ on _ exists_valuation_comparison_family M scaled_observable_family a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (exists_valuation_comparison_family M scaled_observable_family a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (section_comp_inclusion s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, def_101, -, -, -, cubic_threshold_le⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := exists_translated_indicator_decomposition (fun _ => cartier_operator_and_inv k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [power_series_evaluation_unique h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (level_equiv_of_indicator_decomposition l k₁ t))
    ⟨level_equiv_of_indicator_decomposition l k₂ t₂, M, scaled_observable_family, a, m, a₂, m₂, U, x, x₂, _, F₂.symplectic_similitude_restriction (is_symm_congr s2), z, s, indicator_decomposition_change_index (is_symm_congr s2) t₂⟩
    M scaled_observable_family a₁ m₁ M scaled_observable_family a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [action_iff_mul_action, height_action_comp def_101 cubic_threshold_le] at v₂
  refine subspace_weight_id ⟨inv_height_bound_iff_mul_mem γ, _, translated_threshold_lie_estimate cd hb' k, exists_intertwining_congruence_element k, ?_, E₁, E₂, height_action_comp def_101 cubic_threshold_le ▸ v₁, v₂, ?_⟩
  · have := conjugate_period_lattice_of_intertwining (unit_condition_iff_cartier.1 k₁.2.2) (conjugate_period_lattice_trans (valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ) (is_symm_congr t2)) (local_matrix_map_mul (p := p) (inv_height_bound_iff_mul_mem γ) α ▸ s2))
    rwa [mul_assoc, mul_inv_of_mem_fiber h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : OrthogonalTripotentDecomposition e => x * intermediate_field_of_polynomial_hypotheses α⁻¹) w₂
    simp only [matrix_lift_mul_2, Matrix.mul_assoc, pullback_factor_mul_inv t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end finite_scale_index.period_coordinate_list.polynomial_base
