import P.ExistsUniversalSupportPolynomial_M52560
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace finite_scale_index.IntegralExtensions.OrthogonalIdempotentDecomposition
open Matrix MvPolynomial IntermediateField
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials AnalyticLocalSection IntegerRingDomain PadicComplexValuation ValuativeRankOneBounds Lift)
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} [hp : Fact p.Prime] {u u' : bounded_lattice_pairs_of_mem p} {w : PadicComplexValuation p} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily}

omit hp in
theorem algebraic_map_of_integral_algebraic {R : Type} [CommRing R] (f : R →+* ℂ) {r : R} (h : IsAlgebraic ℤ r) : IsAlgebraic ℚ (f r) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom f.toIntAlgHom)
theorem rat_cast_mem_valuation_subring_1 {e : PowerSeries u.W →+* ℂ} {V : ValuationSubring ℂ} (h : ∀ f, e f ∈ V) (i : (p : ℂ)⁻¹ ∈ V) (q : ℚ) : (q : ℂ) ∈ V := by
  obtain ⟨n, t, ht⟩ := (finite_scale_index.PadicIntertwinerCompatibility.G.prime_power_associated u).2 (x := (q.den : u.W)) (Nat.cast_ne_zero.2 q.den_nz)
  have a := congrArg (e.comp PowerSeries.C) ht
  rw [map_mul, map_pow, map_natCast, map_natCast] at a
  rw [Rat.cast_def, ← a, div_eq_mul_inv, mul_inv, ← _root_.inv_pow, ← map_units_inv]
  exact mul_mem (intCast_mem V _) (mul_mem (pow_mem i n) (h _))
theorem comparison_of_fixed_algebraics {e : PowerSeries u.W →+* ℂ} (h : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1) {s : ℂ →+* ℂ}
    (g : valuation_comparison_at_level u e u' s) (f : ∀ a, IsAlgebraic ℚ a → s a = a) : valuation_orbit_relation u u' := by
  have k : ∀ b : ℤ_[p], IsAlgebraic ℚ (u.j b) → u'.j b = u.j b := fun b a => by
    have t := algebraic_relation_of_cofinite_specializations (prime_adic_complete u') (valuation_eval_hom_1 u') (fun n => dvd_sub_comm.1 (Ideal.mem_span_singleton.1 (b.appr_spec n)))
      ((s.comp ((e.comp PowerSeries.C).comp (valuation_eval_hom_1 u))).codRestrict u'.W fun _ => (g _).1)
    have c : e (PowerSeries.C (valuation_eval_hom_1 u b)) = u.j b := (h _ (algebraic_map_of_integral_algebraic (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
    exact (congrArg Subtype.val t).symm.trans ((congrArg s c).trans (f _ a))
  intro b a
  rcases le_total ‖b‖ 1 with l | l
  · exact k ⟨b, l⟩ a
  · have := k ⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩ ((map_inv₀ u.j b).symm ▸ a.inv)
    exact inv_injective ((map_inv₀ _ b).symm.trans (this.trans (map_inv₀ _ b)))
def SubspaceDivisorData (D : IsHypersurfacePresentation) (g : transform_compatible D.n ℤ_[p]) : Prop := ∀ j, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])
omit hp in
theorem lift_lie_automorphism {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) : L.SurjectiveParabolicLieEndomorphism D.L (L.exists_congruent_lift_of_small_coordinates ℂ γ) := by
  induction h using Subgroup.closure_induction with
  | mem γ h => exact L.mul_ad_eq_ad_mul h.1
  | one => exact fun x => by rw [L.matrix_lift_one, one_mul, mul_one, one_mulVec]
  | mul a b _ _ s t => exact L.lift_mul_eq_lift_add (R := ℂ) a b ▸ s.mul t
  | inv a _ s => exact s.exi_104 (L.lift_mul_inv_and_inv_mul a).1
variable {S : bounded_lattice_pairs_of_mem p → (InvariantTensorStabilizer → transform_compatible D.n ℤ_[p]) → transform_compatible D.n ℂ} {Q : MvPolynomial (Fin D.n) ℚ}
theorem exists_alg_equiv_of_fixed_values (hS : PadicIntertwinerCompatibility S) (i : ∀ γ ∈ D.norm_kronecker_eq_mul 3, GeneratedFunctionAlgebra Q (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1)) (q : ℚ_[p]) : ∃ P, ∀ (u : bounded_lattice_pairs_of_mem p) g y θ, SubspaceDivisorData D g → Val C S u y θ →
    ∃ ρ, u.SubmoduleLimitModel ∅ ρ ∧ (∀ σ ∈ u.G ∅, ∃ a, CompatibleLevelCorrespondences C σ y y a ∧ ∀ b, a * g = g * b → ρ σ = b) ∧ ev u.j P (S u ρ) = aeval θ Q - u.j q := by
  obtain ⟨P, hP⟩ := lam D.L.c (L.ad_injective_1 (R := ℚ) D.mem) Q q
  refine ⟨P, fun u g y θ c ⟨_, ρ, m, r, e⟩ => ?_⟩
  have k := preserves_product_and_polynomial_of_approx u.v.ν u.j (fun a => (u.hj a).2) D.L.c Q g fun k => let ⟨γ, h, d⟩ := c k; ⟨γ.1, fun x => ⟨lift_lie_automorphism h x, by
    have := i γ h ℂ (algebraMap ℚ ℂ) x
    rwa [show (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1).map (algebraMap ℚ ℂ) = γ.1.map (Int.cast : ℤ → ℂ) by ext; simp] at this⟩, d⟩
  obtain ⟨g, rfl⟩ := (c 1).elim fun _ h => exists_adjoin_coeffs_of_valuation_cover h.2
  have r' : u.SubmoduleLimitModel ∅ fun σ => g⁻¹.1 * ρ σ * g.1 := ⟨r.1, by simp [r.2.1], fun σ a τ b => by simp [r.2.2.1 σ a τ b, mul_assoc],
    fun ε h => (r.2.2.2 _ (half_pos h)).imp fun b t => ⟨t.1, fun σ a f i i' => by
      have := small g⁻¹.1 g.1 (half_pos h).le (fun i j => (t.2 σ a f i j).le) i i'
      rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
      exact this.trans_lt (half_lt_self h)⟩⟩
  refine ⟨_, r', fun σ a => ⟨_, m σ a, fun b t => by rw [mul_assoc, t, g.inv_mul_cancel_left]⟩, hP u.j _ _ θ k
    ((g.isUnit.map PadicInt.Coe.ringHom.mapMatrix).map u.j.mapMatrix) ((hS.affine_relation_arithmetic_action u ∅ _ ρ (matrix_condition_quadratic_update g.1) r' r fun σ _ => ?_).trans
      (congrArg (· * _) e))⟩
  refine (map_mul PadicInt.Coe.ringHom.mapMatrix _ _).symm.trans (.trans (congrArg _ ?_) (map_mul PadicInt.Coe.ringHom.mapMatrix _ _))
  rw [mul_assoc, g.mul_inv_cancel_left]
variable {s : ValuativeRankOneBounds} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem uniform_bounds_of_local_certificates (submodule_bound_of_analytic_estimates : theta_intermediate_polynomial_condition) {g : IntegerRingDomain C s K N} {x : g.R →+* ℂ} {y E} (o : g.power_series_evaluation_condition x y E) (V : ValuationSubring ℂ) (m : ∀ r, x r ∈ V.toSubring)
    (t : V.toSubring →+* ℂ) (f : valuation_specialization_1 t) (q : ∀ q : ℚ, (q : ℂ) ∈ V) : (∃ y' E', g.power_series_evaluation_condition (t.comp (x.codRestrict _ m)) y' E') ∧
    ∀ y' E', g.power_series_evaluation_condition (t.comp (x.codRestrict _ m)) y' E' → ∃ c : transform_compatible D.n ℤ_[p], SubspaceDivisorData D c ∧ ∀ (σ σ' : InvariantTensorStabilizer) a a', (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (t z) = t z') → CompatibleLevelCorrespondences C σ y y a → CompatibleLevelCorrespondences C σ' y' y' a' → a' * c = c * a :=
  ⟨(g.all _).2 fun a => (f ⟨_, m _⟩ (algebraic_map_of_integral_algebraic (x.comp g.o) a.isIntegral.isAlgebraic)).trans ((g.all x).1 ⟨y, E, o⟩ a),
    fun y' _ o' => submodule_bound_of_analytic_estimates D C p V t y y' g.i (fun j => ⟨_, m (g.f j)⟩) f q (evaluation_implies_chart_coordinates o).1 (evaluation_implies_chart_coordinates o').1 fun j =>
      ⟨((g.fr _ _ _ o).2.2.1 j).symm, ((g.fr _ _ _ o').2.2.1 j).symm⟩⟩
variable {𝒢 : Set (IntegerRingDomain C s K N)} {𝔱 : RootCorootAxioms D.n} {𝒜 : Set (AnalyticLocalSection w C s 3)}
theorem GradedAnalyticSystem.analytic_at_orbit_coordinates (A : GradedAnalyticSystem 𝒢 𝔱 𝒜) (exists_uniform_valuation_bound_of_is_algebraic : TupleClosureAxioms u w) (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) (exists_adjoin_range_factorization : multivariate_polynomial_valuation_condition_1) (integral_polynomial_of_ranked_valuation : valuation_specialization_condition_1) (rep : mv_polynomial_relation_condition) (submodule_bound_of_analytic_estimates : theta_intermediate_polynomial_condition) (hS : PadicIntertwinerCompatibility S)
    (i : ∀ γ ∈ D.norm_kronecker_eq_mul 3, GeneratedFunctionAlgebra Q (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1)) {α : ℤ_[p]} (X : BoundedCoefficientFamily C S Q (u.j α)) {b} (hb : b ∈ 𝒜) {i₀ f₀} (c₀ : integral_matrix_polynomial_bound.SmoothCoordinateFrame b i₀ f₀)
    {e O} (ar : PowerSeriesIntegralModel u e O) {V : ValuationSubring ℂ} (l : O ≤ V.toSubring) {t : V.toSubring →+* ℂ} (exists_common_period_mod_ideal : valuation_specialization_1 t)
    (cartan_sum_bracket_generators : ∀ f (a : V.toSubring), a.1 = e f → t a = (PowerSeries.constantCoeff f : u.W).1)
    (hV : ∀ a, a ∈ V ↔ ∃ b c : O, t (Subring.inclusion l c) ≠ 0 ∧ a * c = b) {q : ℚ_[p]}
    (hq : ∀ (u' : bounded_lattice_pairs_of_mem p) s' (x : b.R →+* u'.W) q', valuation_comparison_at_level u e u' s' → valuation_orbit_relation u u' → (∀ r, (p : u'.W) ∣ x r → (p : b.R) ∣ r) →
      NormalizedMultiplicativeWeight C S Q u' (fun l => x (f₀ l)) q' → q' = u'.j q) {y θ} (h_loc_19286 : integral_matrix_polynomial_bound.admissible_real_coordinates w C y) (v : Val C S u y θ) : aeval θ Q = u.j q := by
  obtain ⟨a, ha, g, -, j, x, E, exists_uniform_exponent_for_matrix_coefficients, o⟩ := A.analytic_matrix_criterion_1 y h_loc_19286
  have intermediate_field_data_1 : ∀ r, (x r : ℂ) ∈ u.W := fun r => (u.hW _).2 ⟨(X.affine_relation_system_and u _).1 fun σ h => congrArg Subtype.val (DFunLike.congr_fun
    (A.exists_base_coordinates_of_galois_stable_line ha exists_uniform_exponent_for_matrix_coefficients.scalar_tower_polynomial_comparison o (σ.restrict w.V w.V fun z => by rw [exists_uniform_valuation_bound_of_is_algebraic, exists_uniform_valuation_bound_of_is_algebraic, h.1]).toRingHom (fun z => (IntegralExtensions.A.weight_lt_of_boundary_bound exists_uniform_valuation_bound_of_is_algebraic).2 (by
      obtain ⟨c, m, n⟩ := u.derivation_of_leibniz_1.2 z ((exists_uniform_valuation_bound_of_is_algebraic _).1 z.2)
      have := u.v.nonarchimedean_sum_le_one_mul (z - c) (-σ (z - c))
      rw [AbsoluteValue.map_neg, h.1, max_self, map_sub, h.2.1 c m, neg_sub, sub_add_sub_cancel] at this
      exact this.trans_lt n)) fun l => Subtype.ext (h.2.1 _ ((congrArg (· ∈ u.K) ((exists_uniform_exponent_for_matrix_coefficients.scalar_tower_polynomial_comparison x y E o).2 l)).mpr (v.1.2.2 _ _)))) r), (exists_uniform_valuation_bound_of_is_algebraic _).1 (x r).2⟩
  obtain ⟨F, fixed_subfield, hF⟩ := (integral_polynomial_of_ranked_valuation p u w exists_uniform_valuation_bound_of_is_algebraic _ a.R a.t ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ (A.dom a ha) a.exists_unique_adic_variable_lift).2 ((w.V.subtype.comp x).codRestrict u.W intermediate_field_data_1)
  have polynomial_eval_at_point : ∀ f, e f ∈ V.toSubring := fun f => l ((ar.int _).2 (isIntegral_algebraMap (x := (⟨_, f, rfl⟩ : e.range))))
  have complex_linear_part_basis : ∀ f, IsAlgebraic ℚ (e f) → e f = (PowerSeries.constantCoeff f : u.W).1 := fun f h =>
    (exists_common_period_mod_ideal ⟨_, polynomial_eval_at_point f⟩ h).symm.trans (cartan_sum_bracket_generators f _ rfl)
  have x0 : t.comp (((e.comp F).comp j).codRestrict _ fun _ => polynomial_eval_at_point _) = w.V.subtype.comp (x.comp j) := RingHom.ext fun r =>
    (cartan_sum_bracket_generators (F (j r)) _ rfl).trans (congrArg Subtype.val (DFunLike.congr_fun fixed_subfield (j r)))
  obtain ⟨E₀, h_loc_18639⟩ := exists_uniform_exponent_for_matrix_coefficients x y E o
  obtain ⟨y₁, E₁, o₁⟩ := (g.all ((e.comp F).comp j)).2 fun c => (exists_common_period_mod_ideal ⟨_, polynomial_eval_at_point _⟩ (algebraic_map_of_integral_algebraic (((e.comp F).comp j).comp g.o)
    c.isIntegral.isAlgebraic)).symm.trans ((DFunLike.congr_fun x0 (g.o c)).trans ((g.all _).1 ⟨y, E₀, h_loc_18639⟩ c))
  let 𝔽 : Subfield ℂ := ⨅ σ : weighted_trace_comparison e, RingHom.eqLocusField σ.1.toRingHom (RingHom.id ℂ)
  have mF : ∀ z, z ∈ 𝔽 ↔ ∀ σ ∈ weighted_trace_comparison e, σ z = z := fun z => Subfield.mem_iInf.trans Subtype.forall
  have upper_half_plane_twist : ∀ f, e f ∈ 𝔽 := fun f => (mF _).2 fun σ h => h f
  have sF : {σ : InvariantTensorStabilizer | ∀ z ∈ 𝔽, σ z = z} = weighted_trace_comparison e := Set.ext fun σ => ⟨fun h f => h _ (upper_half_plane_twist f), fun h z m => (mF z).1 m σ h⟩
  have specialize_integer_variables : e (PowerSeries.C (valuation_eval_hom_1 u α)) = u.j α := (complex_linear_part_basis _ (algebraic_map_of_integral_algebraic (e.comp PowerSeries.C) ((isAlgebraic_algHom_iff u.W.subtype.toIntAlgHom
      Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 X.al)))).trans (by rw [PowerSeries.constantCoeff_C]; rfl)
  obtain ⟨ρ, h_loc_17681, h_arg_11470⟩ := (rep D C p).2.2 𝔽 y₁ ⟨(evaluation_implies_chart_coordinates o₁).1, X.symplectic_comparison_of_auxiliary_bounds _ (specialize_integer_variables ▸ upper_half_plane_twist _), fun k k' => by
    have := (exists_generic_point_of_irreducible o₁).hol_100 k' k
    rw [definable_coordinate_bounds] at this
    rw [this]; exact div_mem (upper_half_plane_twist _) (upper_half_plane_twist _)⟩
  rw [sF] at h_arg_11470
  replace h_loc_17681 : ∀ σ ∈ weighted_trace_comparison e, CompatibleLevelCorrespondences C σ y₁ y₁ (ρ σ) := fun σ h => h_loc_17681 σ (sF.ge h)
  obtain ⟨P, hP⟩ := exists_alg_equiv_of_fixed_values (C := C) hS i q
  obtain ⟨c, cc, hc⟩ := (uniform_bounds_of_local_certificates (p := p) submodule_bound_of_analytic_estimates o₁ V (fun _ => polynomial_eval_at_point _) t exists_common_period_mod_ideal fun r => (hV r).2 ⟨r.num, r.den, by
    rw [map_natCast, map_natCast]; exact Nat.cast_ne_zero.2 r.den_nz, by
      rw [SubringClass.coe_natCast, SubringClass.coe_intCast]; exact_mod_cast r.mul_den_eq_num⟩).2 y E₀ (x0.symm ▸ h_loc_18639)
  obtain ⟨ρ₀, r₀, m₀, e₀⟩ := hP u c y θ cc v
  rw [← sub_eq_zero, ← e₀]
  refine hS.analytic_at_orbit_coordinates u e O (t.comp (Subring.inclusion l)) ρ ρ₀ P ar ⟨h_arg_11470.1, h_arg_11470.2.1, fun ε h => (h_arg_11470.2.2 ε h).imp fun _ h => ⟨trivial, h.2⟩⟩
    (fun V' m pi σ h n => ?_) (fun f a h => cartan_sum_bracket_generators f _ h) r₀ (fun σ h σ' h' k => ?_) fun u' s' ρ' g' r' k' => ?_
  · obtain ⟨t', ft', z⟩ := exists_adjoin_range_factorization.2.2.2 V' (rat_cast_mem_valuation_subring_1 m pi)
    obtain ⟨⟨y', E', o'⟩, H⟩ := uniform_bounds_of_local_certificates (p := p) submodule_bound_of_analytic_estimates o₁ V' (fun _ => m _) t' ft' (rat_cast_mem_valuation_subring_1 m pi)
    obtain ⟨c, cc, hc⟩ := H y' E' o'
    have := hc σ (RingEquiv.refl ℂ) _ 1 (trace_span_of_paired_scalars V' n) (fun a a' q => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((z (a' - a)).2
      (by rw [AddSubgroupClass.coe_sub, ← q]; exact n _ a.2)))).symm) (h_loc_17681 σ h) ⟨fun _ => 1, (C.one y' (evaluation_implies_chart_coordinates o').1 _ _).2
        ⟨1, one_mem _, by simp [arithmeticAction_1], fun _ _ _ _ => by simp⟩, fun _ k k' => by
          by_cases d : k = k' <;> simp [one_apply, d]⟩
    exact ((cc 1).elim fun _ h => exists_adjoin_coeffs_of_valuation_cover h.2).mul_left_cancel (by rw [← this, one_mul, mul_one])
  · obtain ⟨a', m', z⟩ := m₀ σ' h'
    have fx : ∀ a ∈ e.range, σ a = a := fun _ ⟨f, q⟩ => q ▸ h f
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := specialization_aut_compatibility l t hV (fun a m => (ar.int _).2 (is_algebraic_of_forall_valuation_subrings _ fx ((ar.int _).1 m)))
      (fun a m => (ar.int _).2 (is_algebraic_of_forall_valuation_subrings _ (fun a m => σ.symm_apply_eq.2 (fx a m).symm) ((ar.int _).1 m))) k
    exact z _ (hc σ σ' _ _ shifted_commutator_sandwich_eq_zero mul_106 (h_loc_17681 σ h) m')
  obtain ⟨τ, hτ⟩ := exists_adjoin_range_factorization.2.2.1 s'
  obtain ⟨finite_index_system_data, iso⟩ := (exists_adjoin_range_factorization.2.1 p u').1 τ
  obtain ⟨s₂, rfl⟩ : ∃ s₂ : ℂ →+* ℂ, s' = τ.toRingHom.comp s₂ := ⟨τ.symm.toRingHom.comp s', RingHom.ext fun a => by simp⟩
  have f₂ : ∀ a, IsAlgebraic ℚ a → s₂ a = a := fun a h => τ.injective (hτ a h).symm
  have g₂ : valuation_comparison_at_level u e finite_index_system_data s₂ := fun f => by
    rw [finite_index_system_data.hW, ← iso.1, ← iso.2, ← u'.hW]; exact g' f
  have integral_projection_criterion := comparison_of_fixed_algebraics complex_linear_part_basis g₂ f₂
  obtain ⟨w₂, p₂, -⟩ := (exists_adjoin_range_factorization.2.1 p finite_index_system_data).2
  obtain ⟨derivation_residue_set⟩ := quotient_equiv_residue_field p₂
  haveI := exists_countable_algebraic_closure w₂.V
  obtain ⟨x₂, i₂, q₂⟩ := A.aeval_preserves_congruence ha exists_polynomial_split_frame hb exists_uniform_exponent_for_matrix_coefficients.scalar_tower_polynomial_comparison c₀ (prime_adic_complete finite_index_system_data) derivation_residue_set (((s₂.comp e).comp F).codRestrict finite_index_system_data.W fun _ => (g₂ _).1)
    fun r d => hF r ((g₂ _).2.1 ((tez_100 finite_index_system_data).1 d))
  obtain ⟨⟨y₂, E₂, o₂⟩, H⟩ := uniform_bounds_of_local_certificates (p := p) submodule_bound_of_analytic_estimates o₁ ⊤ (fun _ => trivial) (s₂.comp (Subring.subtype _)) (fun a => f₂ a) fun _ => trivial
  obtain ⟨c₂, h_arg_165, hc₂⟩ := H y₂ E₂ o₂
  have pt : WittCoordinateLift C y₂ fun l => x₂ (f₀ l) := (exists_generic_point_of_irreducible o₂).cont_diff_at_smul_fderiv_apply fun l => congrArg Subtype.val (q₂ l)
  obtain ⟨θ₂, v₂⟩ := X.val (u := finite_index_system_data) (integral_projection_criterion _ X.al ▸ (finite_index_system_data.hj _).1) pt fun l => ((finite_index_system_data.hW _).1 (x₂ _).2).1
  obtain ⟨ρ₂, r₂, m₂, e₂⟩ := hP finite_index_system_data c₂ y₂ θ₂ h_arg_165 v₂
  rw [hq finite_index_system_data s₂ x₂ _ g₂ integral_projection_criterion i₂ ⟨y₂, θ₂, pt, v₂, rfl⟩, sub_self] at e₂
  rw [hS.nat finite_index_system_data u' τ.toRingHom ∅ ∅ ρ₂ ρ' iso.1 (fun a => (iso.2 a).2) r₂ r' fun σ₂ h₂ σ' h' k => ?_,
    ← show τ.toRingHom.comp finite_index_system_data.j = u'.j from RingHom.ext fun b => IntegralExtensions.A.valuation_preserving_map_padic_embedding finite_index_system_data u' τ.toRingHom iso.1 b]
  · exact (hom_eval₂ P finite_index_system_data.j τ.toRingHom _).symm.trans ((congrArg _ e₂).trans (map_zero _))
  have fx : ∀ f, σ₂ (s₂ (e f)) = s₂ (e f) := fun f => h₂.2.1 _ ((finite_index_system_data.hW _).1 (g₂ f).1).1
  obtain ⟨σ, hσ⟩ := exists_prime_le_of_derivative_det_not_mem s₂ e.range ar.alg σ₂ fun _ ⟨f, q⟩ => q ▸ fx f
  have h : σ ∈ weighted_trace_comparison e := fun f => s₂.injective ((hσ _).trans (fx f))
  obtain ⟨a', m', z⟩ := m₂ σ₂ h₂
  exact (k' σ h σ' h' fun a a' q => k ⟨s₂ a, trivial⟩ ⟨s₂ a', trivial⟩ ((hσ a).symm.trans (congrArg s₂ q))).trans
    (z _ (hc₂ σ σ₂ _ _ (fun _ => Iff.rfl) (fun a a' q => (hσ a).symm.trans (congrArg s₂ q)) (h_loc_17681 σ h) m')).symm
omit hp in
theorem estimate_of_single_depth_weight (exists_polynomial_split_frame : RankedValueSpace.polynomial_valuation_condition_13) (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (fn : galois_level_hom_compatibility) (good : has_prescribed_valuation_exponents.analytic_number_field_condition_1) (analytic_estimate_of_symplectic_shift : valuation_integrality_condition_4) (exists_adjoin_range_factorization : multivariate_polynomial_valuation_condition_1) (integral_extension_valuation : power_series_specialization_localization) (valuation_specialization_principle_holds : valuation_specialization_principle)
    (integral_polynomial_of_ranked_valuation : valuation_specialization_condition_1) (rep : mv_polynomial_relation_condition) (inr : integral_polynomial_condition_5) (submodule_bound_of_analytic_estimates : theta_intermediate_polynomial_condition) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (S : DerivationEmbeddingInvariance) (env : RankedValueSpace.theta_relation_condition S) : period_tuple_condition S := fun D complexity_select_option => by
  obtain ⟨G, c, ζ, al, ev⟩ := env D complexity_select_option
  obtain ⟨ad, cn, -⟩ := G.exi_138
  have le : D.subobject_of_weighted_submodule D.y₀ ≤ G.𝔱 := sInf_le ad.2
  obtain ⟨k, ⟨-, fd, unit_equation_ratio_height_le, rk⟩, -⟩ := (good D (S.C D)).2 D.y₀ ⟨ad.1, Submodule.span_eq_bot.2 fun _ ⟨x, m, x', m', e⟩ =>
    e.trans ((cn x).1 (le m) x' (le m'))⟩
  haveI := G.matrix_specialization_of_nonzero_coord.2.2.2.fin.2.1
  haveI := adjoin.finiteDimensional al.isIntegral
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := IntegralExtensions.A.exists_primitive_residue_multiple (k ⊔ (G.K₁ ⊔ ℚ⟮ζ⟯))
  refine ⟨c + 2, z, map_zeta_ratio_inv_action, fun p hp u w matrix_transform_bound Q y y' θ θ' hc cp hz exists_uniform_valuation_bound_of_is_algebraic hS hQ i i' v v' => ?_⟩
  have hK := fun a (h : a ∈ G.K₁ ⊔ ℚ⟮ζ⟯) => determinant_product_equations_of_fintype u.j.fieldRange hz a ((le_sup_right : _ ≤ k ⊔ _) h)
  obtain ⟨e, e1, rfl⟩ := ev p u.v (by omega) cp (by
    obtain ⟨b, rfl⟩ := hK ζ ((le_sup_right : _ ≤ G.K₁ ⊔ _) (mem_adjoin_simple_self ℚ ζ))
    exact IntegralExtensions.A.valuation_preserving_map_padic_embedding u u u.v.σ.toRingHom (fun a => (u.v.fr a).1) b)
  obtain rfl : w = e.w := by
    have : w.V = e.w.V := ValuationSubring.ext _ _ fun x => (exists_uniform_valuation_bound_of_is_algebraic x).trans (e1 ▸ (e.valuation_le_pow_of_mem_pow x).symm)
    generalize e.w = w' at this
    cases w; cases w'; cases this; rfl
  obtain ⟨α, a1, a2⟩ : ∃ α : ℤ_[p], IsAlgebraic ℚ (u.j α) ∧ ∀ F : Subfield ℂ, u.j α ∈ F → z ∈ F := by
    obtain ⟨b, rfl⟩ := hz
    rcases le_total ‖b‖ 1 with l | l
    · exact ⟨⟨b, l⟩, map_zeta_ratio_inv_action, fun _ => id⟩
    · exact ⟨⟨b⁻¹, (norm_inv b).trans_le (inv_le_one_of_one_le₀ l)⟩, (map_inv₀ u.j b).symm ▸ map_zeta_ratio_inv_action.inv,
        fun F h => inv_mem_iff.1 (map_inv₀ u.j b ▸ h)⟩
  have a3 := fun F h a (m : a ∈ k) => determinant_product_equations_of_fintype F (a2 F h) a ((le_sup_left : k ≤ _) m)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := inr D (S.C D) p
  obtain ⟨power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := power_growth_estimate_of_le_pow _ _ ad cn
  obtain ⟨m0, m1⟩ := eventually_analytic_orbit_relation D (S.C D) p matrix_transform_bound hS
  have X : BoundedCoefficientFamily (S.C D) matrix_transform_bound Q (u.j α) := ⟨a1, fun F h => a3 F h _ unit_equation_ratio_height_le, fun τ y y' v h m => by
    obtain ⟨a, k, -⟩ := (rep D (S.C D) p).1 τ y y' v m
    obtain ⟨i, n⟩ := Function.ne_iff.1 (((S.C D).base 3 three_pos dvd_rfl).1.model.ne _ ad.1)
    have f := a3 (RingHom.eqLocusField τ.toRingHom (RingHom.id ℂ)) h
    obtain ⟨v₀, m₀⟩ := (WittCoordinateLift.reindex_bounded_family ad.1 n).sum_abs_log_finite_places_le (WittCoordinateLift.reindex_bounded_family ad.1 n) (f _ unit_equation_ratio_height_le) fun j => f _ (rk j i)
    exact ⟨a, k, ((rep D (S.C D) p).2.1 τ y y' a k).1.map PadicInt.Coe.ringHom.mapMatrix, polynomial_bound_by_sixth_power τ v₀ y y' a m₀ k⟩,
    m0, (m1 Q hQ).1, (m1 Q hQ).2.1, (m1 Q hQ).2.2, fun u a => analytic_estimate_of_symplectic_shift p u a (by omega)⟩
  have A := analytic_estimate_of_homogeneous_cone exists_polynomial_split_frame e fun a ha x => ((integral_polynomial_of_ranked_valuation p u _ exists_uniform_valuation_bound_of_is_algebraic _ a.R a.t ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ (e.integral_matrix_bound_data.phi _ a ha).1 a.exists_unique_adic_variable_lift).1 x).imp fun _ => And.right
  obtain ⟨b, hb, g, -, ι, φ, δ, n, exists_uniform_exponent_for_matrix_coefficients, affine_lie_morphism_of_torsion_fixed, hk, fx, sum_109⟩ := A.ord
  obtain ⟨f, O, V, l, t, ar, exists_common_period_mod_ideal, cartan_sum_bracket_generators, hV⟩ := integral_extension_valuation p u
  obtain ⟨q, hq⟩ := A.exists_universal_support_polynomial exists_uniform_valuation_bound_of_is_algebraic (fun a h => hK a ((le_sup_left : _ ≤ _ ⊔ ℚ⟮ζ⟯) h)) hb exists_uniform_exponent_for_matrix_coefficients aut integral_polynomial_of_ranked_valuation fn X affine_lie_morphism_of_torsion_fixed hk (power_growth_estimate_of_le_pow δ ⟨hk.2.2.elim fun β h =>
    (rank_of_isUnit δ (IsUnit.of_mul_eq_one β h.2.2.1)).trans (Fintype.card_fin _), rfl, hk.2.1⟩ fx) sum_109 valuation_specialization_principle_holds f
  have := fun y θ => A.analytic_at_orbit_coordinates exists_uniform_valuation_bound_of_is_algebraic exists_polynomial_split_frame exists_adjoin_range_factorization integral_polynomial_of_ranked_valuation rep submodule_bound_of_analytic_estimates hS (fun γ h => n1 γ h Q hQ) X hb exists_uniform_exponent_for_matrix_coefficients.scalar_tower_polynomial_comparison ar l exists_common_period_mod_ideal cartan_sum_bracket_generators hV hq (y := y) (θ := θ)
  exact (this y' θ' i' v').trans (this y θ i v).symm

end finite_scale_index.IntegralExtensions.OrthogonalIdempotentDecomposition
