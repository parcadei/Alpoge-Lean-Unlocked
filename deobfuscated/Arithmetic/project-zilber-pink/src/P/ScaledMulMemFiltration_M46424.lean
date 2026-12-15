import P.ProjectiveGeneratorsTrdegBound_M34195
import P.ExistsResidueSpecialization_M35742
import P.EvalProductCoeffRelation_M60806

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.PrimeIdealEstimates
open MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N p M : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {v : PadicComplexValuation p} {y : complex_coordinate_condition D.n ℝ}
  {R R' Q Q' B : Type} [CommRing R] [CommRing R'] [CommRing Q] [CommRing Q'] [CommRing B] {δ : W.ModularDivisibilityData v M R} {δ' : W.ModularDivisibilityData v M R'}
  {δ₁ : W.ModularDivisibilityData v M Q} {η : R →+* Q} {η' : R' →+* Q} {S S' : Subring W.F} {i i' : Fin (C.r 3)} {j j' : Fin W.n}

abbrev LocalAutomorphismCompatibility (δ₁ : W.ModularDivisibilityData v M Q) (δ' : W.ModularDivisibilityData v M R') (η' : R' →+* Q) : Prop :=
  W.S δ'.j ≤ δ₁.S ∧ ∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b
theorem exi_145 (c : LocalAutomorphismCompatibility δ₁ δ' η') {x} (t : δ₁.EtaleSolution x y) : W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v (x.comp η')).comp δ'.φ) := fun a =>
  (congrArg (valuation_nat_eq_one_of_comap_eq v x) (c.2 a ⟨a, c.1 a.2⟩ rfl)).symm ▸ t ⟨a, c.1 a.2⟩
variable (A : W.LocalArithmeticCompatibility H N)
def pair_eq_code_of_equality (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.indexed_value_mem l⟩
def com_109 (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.residue_mem_subring
theorem coordinate_reduction_hom : pair_eq_code_of_equality A j (W.i j) = 1 := Subtype.ext (div_self (A.ne_zero_of_order_eq_one j))
include A
theorem exists_unique_adic_variable_lift (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (δ : W.ModularDivisibilityData v M R) : δ.φ.Etale := ((etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift δ.j).1).2.2.2.1 R δ.φ).1.1 δ.transfer_invariant_valuation_predicate.1
theorem witt_lift_of_restriction (l : W.S j ≤ S) (e : S' = S ⊔ W.S j') {ε : S' →+* ℂ} (t : ∀ a : S', a.1 ∈ S → W.IntegralMatrixHypotheses y a (ε a)) : W.WittCoordinateLift y ε := fun a => by
  have m := l (A.single_mem_weight_space_1 j')
  have n := A.det_pair_ne_zero (j' := j') orbit_approximation_even_scale (A.ne_zero_of_order_eq_one j)
  obtain rfl := e.trans (A.sup_eq_localization l j')
  obtain ⟨k, u⟩ := a.2
  let h : localize_at_element S _ m := ⟨_, le_extension_of_mem m m⟩
  have z := pow_ne_zero k ((IsUnit.of_mul_eq_one (a := h) ⟨_, inv_mem_localization m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.hol_100 (t (h ^ k * a) u) ((t h m).pow k) z
  rwa [map_mul, map_pow, mul_div_cancel_left₀ _ z, show (h ^ k * a).1 / h.1 ^ k = a from mul_div_cancel_left₀ _ (pow_ne_zero k n)] at this
theorem exists_common_valuation_denominator [IsLocalRing B] (χ : S →+* B) (h : ∀ a : S, IsUnit (χ a) → a.1⁻¹ ∈ S) (k : ∀ a, W.κ a ∈ S) (w : ∀ l, W.f i l ∈ S)
    (n : W.ζ 1 i ≠ 0) (u : IsUnit (N : B)) {T} (m : T ∈ C.𝒯 3) (t : ∀ l ∈ T, IsUnit (χ ⟨_, w l⟩)) : ∃ j, W.S j ≤ S := by
  obtain ⟨a, b, c, e⟩ := A.local_orbit_comparison T m i n
  have := congrArg χ (Subtype.ext (by simpa [eval₂_mul] using e) : (N : S) ^ a * (∏ l ∈ T, ⟨_, w l⟩) ^ b =
    ∑ j, ⟨_, eval_mem_of_sup_inf_closed k w (c j)⟩ * ⟨_, eval_mem_of_sup_inf_closed k w (W.U j)⟩)
  simp only [map_mul, map_pow, map_prod, map_sum, map_natCast] at this
  obtain ⟨j, -, q⟩ := IsLocalRing.exists_of_isUnit_sum (this ▸ (u.pow a).mul ((IsUnit.prod_iff.2 t).pow b))
  exact ⟨j, A.unit_action_1.ge.trans (A.pullback_subring_le orbit_approximation_even_scale n k (h N ((map_natCast χ N).symm ▸ u)) w (h _ (isUnit_of_mul_isUnit_right q)))⟩
theorem scaled_mul_mem_filtration (hp : p.Prime) (δ : W.ModularDivisibilityData v M R) {a : 𝓞 K} (h : v.V.valuation (a : K) < 1) : (p : R) ∣ δ.φ (com_109 A _ a) := by
  have := A.fin.1
  have : NumberField K := ⟨⟩
  obtain ⟨x, y, t⟩ := δ.pt
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.transfer_invariant_valuation_predicate.2.2
  refine mem_span_singleton.1 (((Ring.DimensionLEOne.maximalOfPrime (fun z => Nat.cast_ne_zero.2 hp.ne_zero (z.le (x := (p : 𝓞 K)) (by simp)))
    (Ideal.comap_isPrime (δ.φ.comp (com_109 A _)) (span {(p : R)}))).eq_of_le (Ideal.comap_ne_top _ (Ideal.comap_ne_top x
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top)) (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ?_))).ge (x := a) ?_)
  · exact (v.V.valuation_lt_one_iff _).2 (by simpa using v.lt)
  · exact (v.V.valuation_lt_one_iff _).2 ((congrArg _ ((t _).lift_unique_of_jacobian (A.eventually_scale_pow_mul_le t.pow_mul_mem_of_span_mul_le a))).trans_lt h)
variable [Fact p.Prime] {a b : AnalyticLocalSection v C s M} {ι : R →+* a.R} {ι' : R' →+* b.R}
omit A in
theorem up (tendsto_of_completion_fixed : modular_matrix_condition_9) (h : BaseChangeCompatibility a δ ι) (f : R →+* B) (c : FilteredCoefficientConditions p B) : ∃! f' : a.R →+* B, f'.comp ι = f :=
  ((tendsto_of_completion_fixed p _ R _ Fact.out δ.transfer_invariant_valuation_predicate).2 a.R ι h.cp).2.2.2.2.1 B f c
omit A in
theorem exists_bounded_germ_expression (h : BaseChangeCompatibility a δ ι) : IsTraceDualFrame a.d (ι ∘ δ.φ ∘ (W.P δ.j).t) := fun i j => (congrArg _ (h.t j).1.symm).trans (a.dt i j)
variable (P : W.GoodReductionPrime N v)
include P
theorem co (sat : paired_representation_bounds_empty) (h : BaseChangeCompatibility a δ ι) {f} (c : SmoothCoordinateFrame a i f) (l) : ι (δ.φ (pair_eq_code_of_equality A _ l)) = ι (δ.φ (pair_eq_code_of_equality A _ i)) * f l :=
  ((((sat _ _ _ _ W _ H N A p v P M R δ a ι h).2.2.1 _ fun _ => rfl).2 i f c l).symm.trans (mul_comm _ _))
theorem exists_quartic_duplication_matrix (tendsto_of_completion_fixed : modular_matrix_condition_9) (weierstrass_invariants_and_torsion_mem : independent_multiples_small_span_bound) (fb : analytic_continuation_hypothesis_1) (mk : valuation_height_condition_6) (exists_invariant_of_bounded_degree : valuation_product_condition_3) (h : BaseChangeCompatibility a δ ι) (h' : BaseChangeCompatibility b δ' ι') (m : δ₁.DifferentialLieComparison δ 1 η) (c : LocalAutomorphismCompatibility δ₁ δ' η')
    {γ} (g : γ ∈ D.norm_kronecker_eq_mul 3) {x} (t : δ₁.EtaleSolution x y) (t' : δ'.EtaleSolution (x.comp η') (arithmeticAction_1 γ y)) {ι₁ : Q →+* Q'} (cp : val_166 p ι₁) (valuation_det_le_of_span : FilteredCoefficientConditions p B)
    {ζ : Q' →+* B} {ξ coordinate_values} (z : (ζ.comp ι₁).comp η = RingHom.comp ξ ι) (z' : (ζ.comp ι₁).comp η' = RingHom.comp coordinate_values ι') :
    ∃ (c : AnalyticLocalSection v C s M) (e : Q' ≃+* c.R) (δ₂ : W.ModularDivisibilityData v M Q), BaseChangeCompatibility c δ₂ (e.toRingHom.comp ι₁) ∧ δ₂.EtaleSolution x y ∧ ∃ θ θ' k k', Over c a θ k 1 ∧
      Over c b θ' k' (pairing_condition_of_abs_det_le γ.1) ∧ (ζ.comp e.symm.toRingHom).comp θ = ξ ∧ (ζ.comp e.symm.toRingHom).comp θ' = coordinate_values := by
  have le := sup_le δ₁.mul_mem_both.le c.1
  obtain ⟨δ₂, m', t₂, k⟩ := (fb _ _ _ _ W _ H N A p v P M Q δ₁ M R' δ').2 1 _ η' x y (exists_intertwining_congruence_element g) (by simp)
    ⟨fun _ ⟨u, q, e⟩ => c.1 ((A.level_action_eq_self g q).symm.trans e ▸ q), fun a b => ((weierstrass_invariants_and_torsion_mem _ _ _ _ W _ H N A _ _).2.1 γ g a b).imp (@le _) (@le _)⟩
    (fun a b e => c.2 a b ((A.level_action_eq_self g a.2).symm.trans e)) t ((matrix_action_eq_arithmetic_action γ y).symm ▸ t')
  obtain ⟨d, e, h₂⟩ := mk _ _ _ _ W _ H N A p v P M Q δ₂ Q' ι₁ cp
  obtain ⟨⟨θ, q, -⟩, o⟩ := exists_invariant_of_bounded_degree _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R δ a ι η h
  obtain ⟨⟨θ', q', -⟩, o'⟩ := exists_invariant_of_bounded_degree _ _ _ _ W _ H N A p v P M Q δ₂ d _ h₂ M R' δ' b ι' η' h'
  obtain ⟨u, o⟩ := (o θ q).1 _ (k _ _ _ _ _ m)
  obtain ⟨u', o'⟩ := (o' θ' q').1 _ m'
  exact ⟨d, e, δ₂, h₂, t₂, θ, θ', u, u', o, o', (up tendsto_of_completion_fixed h _ valuation_det_le_of_span).unique (by rw [RingHom.comp_assoc, q, ← RingHom.comp_assoc, eval_product_coeff_relation, z]) rfl,
    (up tendsto_of_completion_fixed h' _ valuation_det_le_of_span).unique (by rw [RingHom.comp_assoc, q', ← RingHom.comp_assoc, eval_product_coeff_relation, z']) rfl⟩
theorem compare_etale_solutions (tendsto_of_completion_fixed : modular_matrix_condition_9) (weierstrass_invariants_and_torsion_mem : independent_multiples_small_span_bound) (fb : analytic_continuation_hypothesis_1) (mk : valuation_height_condition_6) (exists_invariant_of_bounded_degree : valuation_product_condition_3) (h : BaseChangeCompatibility a δ ι) (h' : BaseChangeCompatibility b δ' ι') (m : δ₁.DifferentialLieComparison δ 1 η) (c : LocalAutomorphismCompatibility δ₁ δ' η')
    {x} (t : δ₁.EtaleSolution x y) (t' : δ'.EtaleSolution (x.comp η') y) (valuation_det_le_of_span : FilteredCoefficientConditions p B) {ζ : Q →+* B} {ξ coordinate_values} (z : ζ.comp η = RingHom.comp ξ ι)
    (z' : ζ.comp η' = RingHom.comp coordinate_values ι') : ∃ c ∈ W.local_section_set v M, ∃ θ θ' k k' ζ', Over c a θ k 1 ∧ Over c b θ' k' 1 ∧
      RingHom.comp ζ' θ = ξ ∧ RingHom.comp ζ' θ' = coordinate_values := by
  obtain ⟨⟨Q', _, ι₁, cp⟩, k⟩ := tendsto_of_completion_fixed p _ Q _ Fact.out δ₁.transfer_invariant_valuation_predicate
  obtain ⟨ζ, rfl, -⟩ := (k Q' ι₁ cp).2.2.2.2.1 B ζ valuation_det_le_of_span
  obtain ⟨c, e, δ₂, h₂, -, θ, θ', k, k', o, o', q⟩ := exists_quartic_duplication_matrix A P tendsto_of_completion_fixed weierstrass_invariants_and_torsion_mem fb mk exists_invariant_of_bounded_degree h h' m c (one_mem _) t ((one_matrix_action y).symm ▸ t') cp valuation_det_le_of_span z z'
  exact ⟨c, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, det_bound_one ▸ o', q⟩
theorem residue_domain_coordinate_specialization (fb : analytic_continuation_hypothesis_1) (sat : paired_representation_bounds_empty) (h : BaseChangeCompatibility a δ ι) (h' : BaseChangeCompatibility b δ' ι') {f f'} (c : SmoothCoordinateFrame a i f) (c' : SmoothCoordinateFrame b i' f') (valuation_det_le_of_span : FilteredCoefficientConditions p B)
    (pulled_back_operator_condition : IsDomain (B ⧸ span {(p : B)})) {ξ : a.R →+* B} {coordinate_values : b.R →+* B} (e : ∀ l l', ξ (f l) * coordinate_values (f' l') = ξ (f l') * coordinate_values (f' l)) :
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.ModularDivisibilityData v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* B), δ₁.DifferentialLieComparison δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ.comp ι ∧
        ζ.comp η' = coordinate_values.comp ι' :=
  (fb _ _ _ _ W _ H N A p v P M R δ M R' δ').1 B _ _ _ ((Ideal.Quotient.isDomain_iff_prime _).1 pulled_back_operator_condition) (Ideal.mem_span_singleton_self _)
    (fun a u => by simpa [add_comm] using Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ u) 1) valuation_det_le_of_span.toIsHausdorff
    fun l l' u w u' w' e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff => by
      rw [(Subtype.ext e1 : u = pair_eq_code_of_equality A _ l), (Subtype.ext e2 : w = pair_eq_code_of_equality A _ l'), (Subtype.ext spe_100 : u' = pair_eq_code_of_equality A _ l), (Subtype.ext finite_prime_condition_of_max_valuation_diff : w' = pair_eq_code_of_equality A _ l'),
        ξ.comp_apply, ξ.comp_apply, coordinate_values.comp_apply, coordinate_values.comp_apply, co A P sat h c l, co A P sat h c l', co A P sat h' c' l,
        co A P sat h' c' l', map_mul, map_mul, map_mul, map_mul, mul_mul_mul_comm, e, mul_mul_mul_comm]
theorem aeval_option_map_eq_zero_iff (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (tendsto_of_completion_fixed : modular_matrix_condition_9) (submodule_family_closed : derivation_constants_and_algebraic_agreement) (pt : ThetaDivisionTower) (weierstrass_invariants_and_torsion_mem : independent_multiples_small_span_bound) (exists_ring_maps_with_nilpotent_images : smooth_continuity_condition_3) (fb : analytic_continuation_hypothesis_1) (mk : valuation_height_condition_6) (exists_invariant_of_bounded_degree : valuation_product_condition_3) (sat : paired_representation_bounds_empty) :
    local_section_family_condition (W.local_section_set v) := by
  rintro M - a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f i' f' cf cf' B _ W₀ j ξ coordinate_values valuation_det_le_of_span pulled_back_operator_condition hW pr integral_realization cr
  have hp : p.Prime := Fact.out
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, logarithmic_error_bound_1, c, z, z'⟩ := residue_domain_coordinate_specialization A P fb sat h h' cf cf' valuation_det_le_of_span pulled_back_operator_condition cr
  obtain ⟨Q', _, ι₀, cp⟩ := (tendsto_of_completion_fixed p _ Q _ hp δ₁.transfer_invariant_valuation_predicate).1
  obtain ⟨c₁, e₁, h₁⟩ := mk _ _ _ _ W _ H N A p v P _ Q δ₁ Q' ι₀ cp
  generalize e₁.toRingHom.comp ι₀ = ι₁ at h₁
  have op := fun (R : Type) [CommRing R] (δ : W.ModularDivisibilityData v (3 * M) R) (a : AnalyticLocalSection v C s (3 * M)) ι (h : BaseChangeCompatibility a δ ι) =>
    submodule_family_closed p v.V _ R _ hp v.lt P.pr.2.2.1 δ.transfer_invariant_valuation_predicate a.R B ι a.d W₀ j h.cp (exists_bounded_germ_expression h) valuation_det_le_of_span pulled_back_operator_condition fun x r c0 => by
      obtain ⟨⟨δ₃, -, -, k⟩, k', -⟩ := exists_ring_maps_with_nilpotent_images _ _ _ _ W _ H N A p v P _ R δ
      obtain ⟨y, t⟩ := ((exists_ring_maps_with_nilpotent_images _ _ _ _ W _ H N A p v P _ R δ₃).2.1 (x.comp ι)).1 rfl
      obtain ⟨-, δ', -, t'⟩ := (k' (x.comp ι)).2 y ((k _ _).1 t)
      obtain ⟨a', e, h'⟩ := mk _ _ _ _ W _ H N A p v P _ R δ' a.R ι h.cp
      exact e.symm_apply_apply r ▸ hW a' ⟨R, _, δ', _, h'⟩ (x.comp e.symm.toRingHom) y _ (e r) ((h'.on _ _ _).2 ⟨by rwa [eval_product_coeff_relation], rfl⟩)
        fun i => derivation_zero_of_coefficients_zero aev_100 tendsto_of_completion_fixed hp δ.transfer_invariant_valuation_predicate h.cp (exists_bounded_germ_expression h) e.toRingHom a'.tendsto_of_completion_fixed c0 _
  obtain ⟨ζ, rfl, -⟩ := up tendsto_of_completion_fixed h₁ ζ valuation_det_le_of_span
  obtain ⟨x, hx⟩ := (op Q δ₁ c₁ ι₁ h₁).1 ζ
  have key : ∀ (R : Type) [CommRing R] (δ : W.ModularDivisibilityData v (3 * M) R) (a : AnalyticLocalSection v C s (3 * M)) ι, BaseChangeCompatibility a δ ι → ∀ (η : R →+* Q) ξ,
      (ζ.comp ι₁).comp η = RingHom.comp ξ ι → valuation_hom_compatibility a j ξ → ∃ y, δ.EtaleSolution ((x.comp ι₁).comp η) y := fun R _ δ a ι h η ξ z ⟨x₀, y₀, _, o, q⟩ => by
    obtain ⟨θ, t, -⟩ := up tendsto_of_completion_fixed h (ι₁.comp η) c₁.tendsto_of_completion_fixed
    obtain rfl : ζ.comp θ = ξ := (up tendsto_of_completion_fixed h _ valuation_det_le_of_span).unique ((congrArg ζ.comp t).trans z) rfl
    have := ((tendsto_of_completion_fixed p _ R _ hp δ.transfer_invariant_valuation_predicate).2 a.R ι h.cp).2.1
    have := x₀.charZero
    have E := (op R δ a ι h).2 x₀ (x.comp θ) fun r al w w' e e' => by
      obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := q r fun i => derivation_eq_zero_of_algebraic _ al
      obtain ⟨u', v1, v2⟩ := hx (θ r) fun i => derivation_zero_of_coefficients_zero aev_100 tendsto_of_completion_fixed hp δ.transfer_invariant_valuation_predicate h.cp (exists_bounded_germ_expression h) θ c₁.tendsto_of_completion_fixed (fun i => derivation_eq_zero_of_algebraic _ al) _
      rw [Subtype.ext (e.trans u1.symm), Subtype.ext (e'.trans v1.symm)]
      exact mem_subfield_of_algebraic_sequence.symm.trans v2
    have o := ((h.on _ _ _).1 o).1
    exact ((pt _ _ _ _ W _ H N A δ.j).2.2 v.V _ δ.S _ δ.mul_mem_both).1 fun b c e => (congrArg Subtype.val ((E _ ((is_algebraic_map_of_rational e).algHom
      (ι.comp δ.lam).toIntAlgHom)).trans (congrArg x (DFunLike.congr_fun t _)))).symm.trans ((o b).lift_unique_of_jacobian (e ▸ A.eval_rational_period_map o.pow_mul_mem_of_span_mul_le c))
  obtain ⟨y, t⟩ := key R δ a ι h η ξ z pr
  obtain ⟨y', t'⟩ := key R' δ' b ι' h' η' coordinate_values z' integral_realization
  replace t : δ₁.EtaleSolution (x.comp ι₁) y := witt_lift_of_restriction A δ.mul_mem_both.le logarithmic_error_bound_1 fun u k => (m.2.1 ⟨u, k⟩).elim fun _ e =>
    (congrArg (valuation_nat_eq_one_of_comap_eq v (x.comp ι₁)) (e.trans (congrArg δ₁.lam (Subtype.ext (A.one_action_apply u.1) : _ = u)))) ▸ t ⟨u, k⟩
  have c : LocalAutomorphismCompatibility δ₁ δ' η' := ⟨le_sup_right.trans logarithmic_error_bound_1.ge, c⟩
  obtain ⟨γ, g, rfl⟩ := (((pt _ _ _ _ W _ H N A δ'.j).2.1 _).2 y y' (exi_145 c t)).1 (t'.exists_residue_specialization δ'.mul_mem_both.le)
  obtain ⟨d, e, δ₂, h₂, t₂, θ, θ', k, k', o, o', q, q'⟩ := exists_quartic_duplication_matrix A P tendsto_of_completion_fixed weierstrass_invariants_and_torsion_mem fb mk exists_invariant_of_bounded_degree h h' m c g t t' h₁.cp valuation_det_le_of_span z z'
  exact ⟨γ, g, d, ⟨Q, _, δ₂, _, h₂⟩, θ, θ', k, k', _, o, o', q, q', x.comp e.symm.toRingHom, y, _, (h₂.on _ _ _).2 ⟨by rwa [eval_product_coeff_relation], rfl⟩,
    fun r c0 => hx _ fun i => derivation_zero_of_coefficients_zero aev_100 tendsto_of_completion_fixed hp δ₂.transfer_invariant_valuation_predicate h₂.cp (exists_bounded_germ_expression h₂) e.symm.toRingHom c₁.tendsto_of_completion_fixed c0 _⟩
omit A P

theorem integer_ring_criterion_of_saturation (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (tendsto_of_completion_fixed : modular_matrix_condition_9) (smo_100 : differential_valuation_condition_2) (submodule_family_closed : derivation_constants_and_algebraic_agreement) (pt : ThetaDivisionTower) (weierstrass_invariants_and_torsion_mem : independent_multiples_small_span_bound) (exists_ring_maps_with_nilpotent_images : smooth_continuity_condition_3) (fb : analytic_continuation_hypothesis_1) (nhds_within_eq_of_generation_bounds : arithmetic_valuation_condition_2) (mk : valuation_height_condition_6)
    (exists_invariant_of_bounded_degree : valuation_product_condition_3) (sat : paired_representation_bounds_empty) : exists_small_kernel_vector_3 := fun D C s K W _ H N A p _ v P 𝒢 ok => ⟨by
  rintro a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ i f f' cf cf' B _ ξ coordinate_values valuation_det_le_of_span pulled_back_operator_condition e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, logarithmic_error_bound_1, c, z, z'⟩ := residue_domain_coordinate_specialization A P fb sat h h' cf cf' valuation_det_le_of_span pulled_back_operator_condition (ξ := ξ) (coordinate_values := coordinate_values) fun l l' => by rw [e, e, mul_comm]
  have c : LocalAutomorphismCompatibility δ₁ δ' η' := ⟨le_sup_right.trans logarithmic_error_bound_1.ge, c⟩
  obtain ⟨x, y, t⟩ := δ₁.pt
  obtain ⟨y', t'⟩ := ((exists_ring_maps_with_nilpotent_images _ _ _ _ W _ H N A p v P _ R' δ').2.1 (x.comp η')).1 rfl
  obtain ⟨-, p2, projection_eq_of_bracket_eq_zero⟩ := pt _ _ _ _ W _ H N A δ'.j
  exact compare_etale_solutions A P tendsto_of_completion_fixed weierstrass_invariants_and_torsion_mem fb mk exists_invariant_of_bounded_degree h h' m c t (((projection_eq_of_bracket_eq_zero _ _ _ _ δ'.mul_mem_both).2 y' y t').2 (((p2 _).2 y' y (t'.exists_residue_specialization δ'.mul_mem_both.le)).1 (exi_145 c t))) valuation_det_le_of_span z z',
  aeval_option_map_eq_zero_iff A P aev_100 tendsto_of_completion_fixed submodule_family_closed pt weierstrass_invariants_and_torsion_mem exists_ring_maps_with_nilpotent_images fb mk exists_invariant_of_bounded_degree sat, by
  rintro M a ⟨R, _, δ, ι, h⟩ i f cf k _ _ _ ξ ⟨T, hT, ho⟩
  let β := algebraMap (PowerSeries k) (LaurentSeries k)
  let χ := (ξ.comp ι).comp δ.φ
  have p0 : (p : PowerSeries k) = 0 := by rw [← map_natCast PowerSeries.C, CharP.cast_eq_zero, map_zero]
  have p1 : (p : LaurentSeries k) = 0 := by rw [← map_natCast β, p0, map_zero]
  have q : ∀ l, χ (pair_eq_code_of_equality A _ l) = χ (pair_eq_code_of_equality A _ i) * ξ (f l) := fun l => (congrArg ξ (co A P sat h cf l)).trans (map_mul _ _ _)
  have o := mul_ne_zero_iff.1 (((q _).symm.trans ((congrArg χ (coordinate_reduction_hom A)).trans (map_one χ))).trans_ne one_ne_zero)
  obtain ⟨l₀, n₀, m₀⟩ := Set.exists_min_image {l | ξ (f l) ≠ 0} (fun l => (ξ (f l)).order) (Set.toFinite _) ⟨_, o.2⟩
  have h_loc_5247 : Function.Injective β := IsFractionRing.injective _ _
  obtain ⟨Y, χ', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := height_data_reindex χ β h_loc_5247
  have exists_monic_division_degree_bound : ∀ l' l, ξ (f l') ≠ 0 → (ξ (f l) ≠ 0 → (ξ (f l')).order ≤ (ξ (f l)).order) → W.f l' l ∈ Y := fun l' l n u =>
    Set.mem_of_eq_of_mem (div_div_div_cancel_right₀ (A.ne_zero_of_order_eq_one _) _ _).symm (y2 (pair_eq_code_of_equality A _ l) (pair_eq_code_of_equality A _ l') ((q l').trans_ne (mul_ne_zero o.1 n)) (by
      rw [q l, q l', mul_div_mul_left _ _ o.1]; exact valuation_of_independent_coordinates n u))
  have matrix_transform_complexity : ∀ l, ξ (f l) ≠ 0 → W.ζ 1 l ≠ 0 := fun l n z => mul_ne_zero o.1 n (by
    rw [← q, show pair_eq_code_of_equality A _ l = 0 from Subtype.ext (div_eq_zero_iff.2 (.inl z)), map_zero])
  obtain ⟨j', le⟩ := exists_common_valuation_denominator A χ' mixed_anticommutator_eq_scaled_delta (fun c => div_one (W.κ c) ▸ y2 (com_109 A _ c) 1 (by simp) (by
      rw [map_one, div_one]
      exact (IsIntegrallyClosed.isIntegral_iff (R := PowerSeries k)).1 (integral_map_of_integral_int (χ.comp (com_109 A _)) (RingOfIntegers.isIntegral c))))
    (fun l => exists_monic_division_degree_bound l₀ l n₀ (m₀ l)) (matrix_transform_complexity _ n₀) (map_natCast (PowerSeries.C (R := k)) N ▸ (Ne.isUnit fun z =>
      P.pr.2.1 (((CharP.cast_eq_zero_iff k p N).1 z).mul_left 3)).map _) hT fun l m => (IsUnit.of_mul_eq_one
        ⟨_, exists_monic_division_degree_bound l l₀ (ho l m).1 ((ho l m).2 l₀)⟩ (Subtype.ext ((is_form_mul (matrix_transform_complexity _ (ho l m).1) _).trans (div_self (matrix_transform_complexity _ n₀))))).map χ'
  obtain ⟨_, RationalSymplecticTransport, _, δs, -, hδ⟩ := (nhds_within_eq_of_generation_bounds _ _ _ _ W _ H N A p v P).2.2 𝒢 ok M δ.mul_mem_both.exists_finite_valuation_neighborhood.1 δ.eventually_distance_bound_of_rationality
  obtain ⟨a', rfl, x, hx⟩ := hδ j' k (PowerSeries.constantCoeff.comp (χ'.comp (inclusion le))) fun b c e u => by
    obtain ⟨w, hw⟩ := scaled_mul_mem_filtration A Fact.out δ u
    have := h_le_4472 (inclusion le b) 1 1 (com_109 A _ c) ((one_mul _).trans (e.trans (mul_one _).symm))
    rw [map_one, one_mul, show χ (com_109 A _ c) = _ from congrArg (ξ.comp ι) hw, map_mul, map_natCast, p1, zero_mul, zero_mul] at this
    exact (congrArg PowerSeries.constantCoeff ((map_eq_zero_iff β h_loc_5247).1 this)).trans (map_zero _)
  obtain ⟨x', e⟩ := (smo_100 _ _ _ (exists_unique_adic_variable_lift A etale_reduction_of_etale_coordinates (δs a'))).2 k _ x (RingHom.ext fun b => (hx b).symm)
  replace e : ∀ b, x' ((δs a').φ b) = χ' (inclusion le b) := DFunLike.congr_fun e
  obtain ⟨Q, _, δ₁, η, η', ζ, m, -, logarithmic_error_bound_1, c, z, z'⟩ := (fb _ _ _ _ W _ H N A p v P M R δ M _ (δs a')).1 _ ⊥ (ξ.comp ι) (β.comp x') Ideal.isPrime_bot p1
    (fun a u => by simp [Ideal.mem_bot.1 u]) (ad_mul_vec_eq_zero_1 p1).toIsHausdorff fun l l' u w u' w' e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff => by
      rw [β.comp_apply, β.comp_apply, e, e]
      exact h_le_4472 _ _ u w (show u.1 * w'.1 = w.1 * u'.1 by rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff]; unfold LocalEvaluationField.f; ring)
  obtain ⟨x₁, y, t⟩ := δ₁.pt
  obtain ⟨-, δ', ⟨period_pairing_sequence, -, cont_diff_at_smul_fderiv_apply⟩, t'⟩ := ((exists_ring_maps_with_nilpotent_images _ _ _ _ W _ H N A p v P _ _ (δs a')).2.1 (x₁.comp η')).2 y (exi_145 ⟨le_sup_right.trans logarithmic_error_bound_1.ge, c⟩ t)
  obtain ⟨R', _, ι', cp⟩ := (tendsto_of_completion_fixed p _ _ _ Fact.out δ'.transfer_invariant_valuation_predicate).1
  obtain ⟨b, e', h'⟩ := mk _ _ _ _ W _ H N A p v P _ _ δ' R' ι' cp
  obtain ⟨ω, rfl, -⟩ := up tendsto_of_completion_fixed h' x' (ad_mul_vec_eq_zero_1 p0)
  obtain ⟨d, hd, θ, θ', g, g', ζ', u⟩ := compare_etale_solutions A P tendsto_of_completion_fixed weierstrass_invariants_and_torsion_mem fb mk exists_invariant_of_bounded_degree h h' m ⟨by rw [period_pairing_sequence, logarithmic_error_bound_1]; exact le_sup_right,
    fun a b n => (congrArg η' (cont_diff_at_smul_fderiv_apply a)).trans (c _ b n)⟩ t t' (ad_mul_vec_eq_zero_1 p1) z (coordinate_values := β.comp ω) z'
  exact ⟨b, ⟨_, _, δ', _, h'⟩, d, hd, θ, θ', g, g', ζ', ω, u⟩⟩

end finite_scale_index.extended_lie_algebra.PrimeIdealEstimates
