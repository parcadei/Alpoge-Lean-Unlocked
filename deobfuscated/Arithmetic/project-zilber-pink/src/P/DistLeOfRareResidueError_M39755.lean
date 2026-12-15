import P.ExistsFiniteFiberOffExceptionalSet_M78628

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.box_residue
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open Subring (inclusion closure)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y y' : complex_coordinate_condition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : transform_compatible D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : PadicComplexValuation p} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l}
open IsLocalRing
theorem exists_countable_algebraic_closure (V : ValuationSubring ℂ) : IsAlgClosed (ResidueField V) := IsAlgClosed.of_exists_root _ fun P m ir => by
  obtain ⟨Q, e, d, minpoly_eq_of_monic_irreducible⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts P).2
    (Polynomial.map_surjective (residue V) residue_surjective P)) m
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ (R := V) Subtype.val_injective Q
    (d ▸ (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨Q, minpoly_eq_of_monic_irreducible, hz⟩ : IsIntegral V z)
  refine ⟨residue V z, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V ℂ), Polynomial.coe_aeval_eq_eval] at hz
  rw [← e, Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero]
theorem projection_mem_bound (v : PadicComplexValuation p) : (p : v.V) ∈ maximalIdeal v.V := (v.V.valuation_lt_one_iff p).2 v.lt
theorem prime_cast_residue_field_eq_zero (v : PadicComplexValuation p) : (p : ResidueField v.V) = 0 := (map_natCast (residue v.V) p).symm.trans ((residue_eq_zero_iff _).2 (projection_mem_bound v))
theorem witt_lift_parameter_unique {ε ε' : S →+* v.V} (h : W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε)) (h' : W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε')) : ε = ε' :=
  RingHom.ext fun a => Subtype.ext ((h a).lift_unique_of_jacobian (h' a))
section
variable {S₀ S₁ : Type} [CommRing S₀] [CommRing S₁] (𝔪 : Ideal S₀) [𝔪.IsMaximal]
theorem exists_iterate_stable_prime_subset : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : S₀ →+* k), RingHom.ker x = 𝔪 := by
  let := Ideal.Quotient.field 𝔪
  exact ⟨_, _, inferInstance, (algebraMap (S₀ ⧸ 𝔪) (AlgebraicClosure (S₀ ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem exists_map_of_aeval_eq_zero_iff [Algebra.FiniteType ℤ S₀] (hp : p.Prime) (m : (p : S₀) ∈ 𝔪) {k : Type} [Field k] [IsAlgClosed k] (e : (p : k) = 0) :
    ∃ x : S₀ →+* k, RingHom.ker x = 𝔪 := by
  have := Fact.mk hp
  let := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType ℤ (S₀ ⧸ 𝔪) := .of_surjective (Ideal.Quotient.mk 𝔪).toIntAlgHom Ideal.Quotient.mk_surjective
  have : CharP (S₀ ⧸ 𝔪) p := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (Ideal.Quotient.mk 𝔪) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 e
  let := ZMod.algebra (S₀ ⧸ 𝔪) p
  let := ZMod.algebra k p
  have : Algebra.FiniteType (ZMod p) (S₀ ⧸ 𝔪) := .of_restrictScalars_finiteType ℤ _ _
  have := finite_of_finite_type_of_isJacobsonRing (ZMod p) (S₀ ⧸ 𝔪)
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := S₀ ⧸ 𝔪) (M := k)).toRingHom.comp (Ideal.Quotient.mk 𝔪), by
    rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]⟩
theorem padic_etale_realization (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (cmp : general_type_finite_sup_condition) (integral_ring_principle : valuation_derivative_bound_1) (smo_100 : differential_valuation_condition_2) (local_orbit_comparison : matrix_growth_condition_1) {n : ℕ} {t : Fin n → S₀} (specialize_integer_variables : BoundedThetaHom t) {ψ : S₀ →+* S₁}
    (exists_unique_adic_variable_lift : ψ.Etale) (hp : p.Prime) (v : PadicComplexValuation p) (IntegralFieldRealization : ∀ (R : Type) [CommRing R], (S₀ →+* R) → Prop)
    (mp : ∀ (R R' : Type) [CommRing R] [CommRing R'] φ (η : R →+* R'), IntegralFieldRealization R φ → IntegralFieldRealization R' (η.comp φ))
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (x : S₀ →+* k), ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R) (y : R →+* k),
      φ.Etale ∧ IntegralFieldRealization R φ ∧ y.comp φ = x) : ∃ (ι : Type) (_ : Finite ι) (Q : ι → Type) (_ : ∀ a, CommRing (Q a)) (μ : ∀ a, S₁ →+* Q a),
      (∀ a, GradedFractionGenerators p ((μ a).comp ψ ∘ t) ∧ IntegralFieldRealization _ ((μ a).comp ψ)) ∧ ∀ ε : S₁ →+* v.V, ∃ (a : ι) (x : Q a →+* v.V), x.comp (μ a) = ε := by
  have : ∀ 𝔪 : MaximalSpectrum S₀, ∃ (R : Type) (_ : CommRing R) (φ : S₀ →+* R), φ.Etale ∧ IntegralFieldRealization R φ ∧
      ∃ q : Ideal R, q.IsPrime ∧ q.comap φ = 𝔪.1 := fun 𝔪 => by
    have := 𝔪.2
    obtain ⟨k, _, _, x, e⟩ := exists_iterate_stable_prime_subset 𝔪.1
    obtain ⟨R, _, φ, y, a, b, rfl⟩ := h k x
    exact ⟨R, _, φ, a, b, _, RingHom.ker_isPrime y, e⟩
  choose R _ φ h_loc_15386 h_loc_15064 q using this
  obtain ⟨E, hE⟩ := (local_orbit_comparison _ _ R φ h_loc_15386).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, q _⟩
  choose Q _ η η' e1 _ spe_100 _ integral_polynomial_hypothesis_of_aux_conditions _ using fun b => integral_ring_principle S₀ (R b) S₁ (φ b) ψ
  choose F f1 f2 using fun b => cmp _ _ _ (((etale_reduction_of_etale_coordinates _ _ t specialize_integer_variables).2.2.2.1 _ _).1.2 (etale_comp_3 (h_loc_15386 b) (spe_100 b exists_unique_adic_variable_lift))) p (.inr hp)
  refine ⟨Σ b : E, F b, inferInstance, fun z => Localization.Away z.2.1, inferInstance, fun z => (algebraMap (Q z.1) _).comp (η' z.1),
    fun z => ?_, fun ε => ?_⟩
  · rw [RingHom.comp_assoc, ← e1]
    exact ⟨(f1 _ _ z.2.2).2, mp _ _ _ _ (mp _ _ _ _ (h_loc_15064 _))⟩
  have := exists_countable_algebraic_closure v.V
  obtain ⟨b, hb, x₀, e⟩ := hE _ ((residue v.V).comp (ε.comp ψ)) fun a m => by rw [Ideal.mem_bot.1 m, map_zero]
  obtain ⟨x, x1, -⟩ := ((smo_100 _ _ _ (h_loc_15386 b)).1 v.V _ x₀ e).exists
  obtain ⟨ζ, -, rfl⟩ := integral_polynomial_hypothesis_of_aux_conditions b _ x ε x1
  obtain ⟨w, hw, h1⟩ := f2 b _ ((residue v.V).comp ζ) ((map_natCast _ p).trans (prime_cast_residue_field_eq_zero v))
  have u : IsUnit (ζ w) := (residue_ne_zero_iff_isUnit _).1 (h1.trans_ne one_ne_zero)
  exact ⟨⟨⟨b, hb⟩, w, hw⟩, IsLocalization.Away.lift w u, by rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp]⟩
end
variable (A : W.LocalArithmeticCompatibility H N)
include A
theorem exists_scaled_comparison_maps (etale_reduction_of_etale_coordinates : specialization_differential_valuation) {R : Type} [CommRing R] (δ : W.ModularDivisibilityData v M R) (e : j = δ.j) : ∃ φ : W.S j →+* R, φ.Etale ∧
    (∀ b, φ b = δ.φ ⟨b.1, e ▸ b.2⟩) ∧ ∀ x y, δ.EtaleSolution x y → W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v (RingHom.comp x φ)) := by
  subst e
  exact ⟨δ.φ, (bounded_theta_hom_iff_etale A etale_reduction_of_etale_coordinates _).1 δ.transfer_invariant_valuation_predicate.1, fun _ => rfl, fun _ _ h => h.exists_residue_specialization δ.mul_mem_both.le⟩
variable (P : W.GoodReductionPrime N v)
include P
theorem exists_witt_lift_specialization (h : admissible_real_coordinates v C y) : ∃ j, ∃ ε : W.S j →+* v.V, W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε) := by
  obtain ⟨i, m, n, wed_100, T, hT, hu⟩ := h
  obtain ⟨ε, t⟩ := exists_valuation_ring_lift (S := W.NormalizedMultiplicativeWeight y v.V.toSubring) v fun s => (mem_normalized_weight_iff m).1
  have k := fun a => (mem_normalized_weight_iff (O := v.V.toSubring) m).2 ⟨_, (eventually_weighted_matrix_condition A v.V a).2, A.eventually_scale_pow_mul_le m a⟩
  have f := fun l => (mem_normalized_weight_iff (O := v.V.toSubring) m).2 ⟨_, wed_100 l, A.integral_matrix_of_theta_ratio m n l⟩
  have exists_uniform_adjoint_residual_bound : ∀ a, IsUnit (ε a) → a.1⁻¹ ∈ W.NormalizedMultiplicativeWeight y v.V.toSubring := fun a u => (mem_normalized_weight_iff m).2 ⟨_, by
    obtain ⟨b, e⟩ := u.exists_right_inv
    exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) ▸ b.2 : (ε a).1⁻¹ ∈ v.V), A.exi_104 (t a) (u.map v.V.subtype).ne_zero⟩
  have z := ((A.reg y m i).1 n).1
  have hlo_163 : IsUnit (ε N) := (map_natCast ε N).symm ▸ (v.V.valuation_eq_one_iff N).2 (valuation_eq_one_1 P)
  obtain ⟨a, r, b, e⟩ := A.local_orbit_comparison T hT i z
  let F : _ → W.NormalizedMultiplicativeWeight y v.V.toSubring := fun l => ⟨_, f l⟩
  let G : _ → W.NormalizedMultiplicativeWeight y v.V.toSubring := fun Q => ⟨_, eval_mem_of_sup_inf_closed k f Q⟩
  have e' : (N : W.NormalizedMultiplicativeWeight y v.V.toSubring) ^ a * (∏ l ∈ T, F l) ^ r = ∑ j, G (b j) * G (W.U j) := (Subring.subtype_injective _) (by
    simp only [map_mul, map_pow, map_natCast, map_prod, map_sum]
    simp only [eval₂_mul] at e
    exact e)
  have u := (hlo_163.pow a).mul (((IsUnit.prod_iff (s := T) (f := fun l => ε (F l))).2 fun l c => (v.V.valuation_eq_one_iff _).2
    ((congrArg _ ((t (F l)).lift_unique_of_jacobian (A.integral_matrix_of_theta_ratio m n l))).trans (hu l c))).pow r)
  rw [← map_prod, ← map_pow, ← map_pow, ← map_mul, e', map_sum] at u
  obtain ⟨j, -, u⟩ := exists_of_isUnit_sum u
  rw [map_mul] at u
  have le := A.unit_action_1.ge.trans (A.pullback_subring_le (j' := j) orbit_approximation_even_scale z k (exists_uniform_adjoint_residual_bound _ hlo_163) f (exists_uniform_adjoint_residual_bound _ (isUnit_of_mul_isUnit_right u)))
  exact ⟨j, ε.comp (inclusion le), t.exists_residue_specialization le⟩
theorem dist_le_of_rare_residue_error (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (smo_100 : differential_valuation_condition_2) (pt : ThetaDivisionTower) (𝔪 : Ideal (W.S j)) [𝔪.IsMaximal] (h : ∀ a, eventually_weighted_matrix_condition A v.V a ∈ maximalIdeal v.V → integer_component_hom A j a ∈ 𝔪) :
    ∃ (ε : W.S j →+* v.V) (y : _), W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε) ∧ RingHom.ker ((residue v.V).comp ε) = 𝔪 := by
  have := exists_countable_algebraic_closure v.V
  have := (etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift j).1).2.1
  obtain ⟨x, rfl⟩ := exists_map_of_aeval_eq_zero_iff 𝔪 P.pr.1 (map_natCast (integer_component_hom A j) p ▸ h p ((map_natCast (eventually_weighted_matrix_condition A v.V) p).symm ▸ projection_mem_bound v)) (prime_cast_residue_field_eq_zero v)
  choose τ hτ using fun b => residue_surjective (x ((W.P j).t b))
  have k : ∀ a, x (integer_component_hom A j a) = residue v.V (eventually_weighted_matrix_condition A v.V a) := fun a => by
    obtain ⟨z, m⟩ := P.pr.2.2.2 _ (a : K).2 (eventually_weighted_matrix_condition A v.V a).2
    have q : eventually_weighted_matrix_condition A v.V (a - z) ∈ maximalIdeal v.V := by
      rw [show eventually_weighted_matrix_condition A v.V (a - z) = p * ⟨_, m⟩ from Subtype.ext (by
        rw [map_sub, map_intCast]; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)]
      exact Ideal.mul_mem_right _ _ (projection_mem_bound v)
    have bracket_quadratic_form_le := RingHom.mem_ker.1 (h _ q)
    have definable_formula_exists_arrays := (residue_eq_zero_iff _).2 q
    rw [map_sub, map_sub, map_intCast, map_intCast, sub_eq_zero] at bracket_quadratic_form_le definable_formula_exists_arrays
    exact bracket_quadratic_form_le.trans definable_formula_exists_arrays.symm
  obtain ⟨ε, e1, e2⟩ := ((smo_100 _ _ _ ((A.exists_unique_adic_variable_lift j).2.2.2.2 (integer_component_hom A j) fun _ => rfl)).1 v.V (eval₂Hom (eventually_weighted_matrix_condition A v.V) τ) x (ringHom_ext
    (fun a => by simp only [RingHom.comp_apply, eval₂Hom_C, k]) fun b => by simp only [RingHom.comp_apply, eval₂Hom_X', hτ])).exists
  obtain ⟨y, t⟩ := ((pt D C s K W l H N A j).2.1 (valuation_nat_eq_one_of_comap_eq v ε)).1.2 fun b a e => by
    have := DFunLike.congr_fun e1 (.C a)
    rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, ← show b = integer_component_hom A j a from Subtype.ext e] at this
    exact congrArg Subtype.val this
  exact ⟨ε, y, t, by rw [e2]⟩
end finite_scale_index.extended_lie_algebra.box_residue
