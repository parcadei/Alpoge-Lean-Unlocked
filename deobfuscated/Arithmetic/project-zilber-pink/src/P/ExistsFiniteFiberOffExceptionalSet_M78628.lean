import P.ExistsRingMapsWithNilpotentImages_M36824

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.box_residue
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open Subring (inclusion closure)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y y' : complex_coordinate_condition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : transform_compatible D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : PadicComplexValuation p} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l}
variable {R R' Q : Type} [CommRing R] [CommRing R'] [CommRing Q]
theorem den {k : Type} [Field k] [NumberField k] (f : k →+* ℂ) (g : 𝓞 k →+* V) (e : ∀ a, (g a).1 = f a) (hp : p ≠ 0)
    (lt : V.valuation p < 1) (w : k) (m : f w ∈ V) : ∃ s b : 𝓞 k, IsUnit (g s) ∧ (s : k) * w = b := by
  let 𝔭 := (IsLocalRing.maximalIdeal V).comap g
  have n : 𝔭 ≠ ⊥ := fun z => Nat.cast_ne_zero.2 hp (z.le (show (p : 𝓞 k) ∈ 𝔭 from by
    rw [Ideal.mem_comap, map_natCast]; exact (V.valuation_lt_one_iff p).2 lt))
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) n (Localization.AtPrime 𝔭)
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) w
  have c0 : algebraMap _ k c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  obtain ⟨r, h⟩ := ValuationRing.cond (algebraMap _ (Localization.AtPrime 𝔭) a) (algebraMap _ _ c)
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
  have u : IsUnit (g s) := IsLocalRing.notMem_maximalIdeal.1 s.2
  simp only [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul,
    (IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors).eq_iff] at h
  rcases h with h | h <;> have h := congrArg (algebraMap _ k) h <;> rw [map_mul, map_mul] at h
  · have q : algebraMap _ k b * (algebraMap _ k a / algebraMap _ k c) = algebraMap _ k s.1 := by field_simp; linear_combination h
    exact ⟨b, s, isUnit_of_mul_isUnit_left (y := ⟨_, m⟩) (by
      rwa [show g b * ⟨_, m⟩ = g s from Subtype.ext ((congrArg (· * _) (e b)).trans
        ((f.map_mul _ _).symm.trans ((congrArg f q).trans (e s).symm)))]), q⟩
  · exact ⟨s, b, u, show algebraMap _ k s.1 * _ = algebraMap _ k b by field_simp; linear_combination -h⟩
theorem valuation_predicate_eq_power_sum [IsDomain R] : IsDomain (R ⧸ Ideal.span {((0 : ℕ) : R)}) :=
  (Ideal.Quotient.isDomain_iff_prime _).2 (by rw [Nat.cast_zero, Ideal.span_singleton_zero]; exact Ideal.isPrime_bot)
variable (A : W.LocalArithmeticCompatibility H N)
def integer_component_hom (j) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.residue_mem_subring
def complexity_functional_splitting (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨W.f (W.i j) l, A.indexed_value_mem l⟩
def perfect_field_interpolant (j j' : Fin W.n) : W.S j := ⟨_, A.single_mem_weight_space_1 j'⟩
def eventually_weighted_matrix_condition (V : ValuationSubring ℂ) : 𝓞 K →+* V := ((algebraMap K ℂ).comp (algebraMap _ K)).codRestrict V fun a => by
  obtain ⟨c, x, -, z⟩ := A.exists_integral_lift_of_integer a
  obtain ⟨c', m, e⟩ := mem_top_specializations_iff.1 (A.integer_image_mem_valuation_ring V a)
  rw [(algebraMap Alg_100 W.F).injective (e.trans z), x] at m
  exact m
theorem eval_component_polynomial (μ : W.S j →+* R) : μ (perfect_field_interpolant A j j') = eval₂ (μ.comp (integer_component_hom A j)) (μ ∘ complexity_functional_splitting A j) (W.U j') := by
  rw [← eval₂_comp_left]
  exact congrArg μ (Subtype.ext (eval₂_comp_left (W.S j).subtype (integer_component_hom A j) (complexity_functional_splitting A j) (W.U j')).symm)
theorem diagonal_product_eq_one : perfect_field_interpolant A j j * ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)
theorem eq_of_comp_splitting_eq {μ ν : W.S j →+* R} (k : μ.comp (integer_component_hom A j) = ν.comp (integer_component_hom A j)) (f : μ ∘ complexity_functional_splitting A j = ν ∘ complexity_functional_splitting A j) : μ = ν := by
  have i : ∀ a b, b * a = 1 → μ b = ν b → μ a = ν a := fun a b e h => left_inv_eq_right_inv (a := μ b)
    (by rw [← map_mul, mul_comm, e, map_one]) (by rw [h, ← map_mul, e, map_one])
  refine ring_hom_ext_of_closure (A.gen j).1 ?_
  rintro ⟨_, m⟩ ((⟨a, rfl⟩ | ⟨l, rfl⟩) | rfl | rfl)
  exacts [DFunLike.congr_fun k a, congrFun f l, i _ N (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (by simp),
    i _ _ (diagonal_product_eq_one A) (by rw [eval_component_polynomial, eval_component_polynomial, k, f])]
include A
theorem witt_lift_of_restriction (m : b ∈ S) (n : b ≠ 0) (e : T = localize_at_element S b m) (le : S ≤ T) {ε : T →+* ℂ} (h : W.WittCoordinateLift y (ε.comp (inclusion le))) : W.WittCoordinateLift y ε := by
  subst e
  rintro ⟨a, k, f⟩
  have u : ε ⟨b, le m⟩ ^ k ≠ 0 := pow_ne_zero _ ((IsUnit.of_mul_eq_one ⟨_, inv_mem_localization m⟩ (Subtype.ext (mul_inv_cancel₀ n))).map ε).ne_zero
  have := A.hol_100 (h ⟨_, f⟩) ((h ⟨b, m⟩).pow k) u
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ n), show (ε.comp (inclusion le)) ⟨_, f⟩ = ε ⟨b, le m⟩ ^ k * ε ⟨a, k, f⟩ by
    rw [← map_pow, ← map_mul]; rfl, show (ε.comp (inclusion le)) ⟨b, m⟩ = ε ⟨b, le m⟩ from rfl, mul_div_cancel_left₀ _ u] at this
theorem lambda_injective (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (δ : W.ModularDivisibilityData v M R) : Function.Injective δ.lam := (injective_iff_map_eq_zero _).2 fun a h => by
  have e := (bounded_theta_hom_iff_etale A etale_reduction_of_etale_coordinates _).2 δ.mul_mem_both.exists_unique_adic_variable_lift
  have q := (etale_reduction_of_etale_coordinates _ _ _ e).2.2.2.1 R δ.lam
  have := δ.transfer_invariant_valuation_predicate.2.1
  simpa using q.2 0 (q.1.1 δ.transfer_invariant_valuation_predicate.1) ⟨e, inferInstance, valuation_predicate_eq_power_sum⟩ ⟨δ.transfer_invariant_valuation_predicate.1, this, valuation_predicate_eq_power_sum⟩ a (h ▸ dvd_zero _)
variable (P : W.GoodReductionPrime N v)
include P
theorem specialized_image_is_unit (δ : W.ModularDivisibilityData v M R) (ξ : R →+* Q) {I : Ideal Q} (h : (p : Q) ∈ I) (h' : ∀ a ∈ I, IsUnit (1 + a)) (a : 𝓞 K)
    (u : IsUnit (eventually_weighted_matrix_condition A v.V a)) : IsUnit ((ξ.comp δ.φ).comp (integer_component_hom A _) a) := by
  have := A.fin.1
  have : NumberField K := {}
  have := (Ideal.Quotient.isDomain_iff_prime _).1 δ.transfer_invariant_valuation_predicate.2.2
  obtain ⟨x, y, e⟩ := δ.pt
  obtain ⟨c, i, m, f⟩ := ((Ideal.comap_isPrime (δ.φ.comp (integer_component_hom A _)) (Ideal.span {(p : R)})).isMaximal fun z =>
    Nat.cast_ne_zero.2 P.pr.1.ne_zero (z.le (show (p : 𝓞 K) ∈ _ from by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _))).exists_inv (x := a) fun m => by
    have := map_dvd x (Ideal.mem_span_singleton.1 m)
    rw [map_natCast, show x (δ.φ.comp (integer_component_hom A _) a) = eventually_weighted_matrix_condition A v.V a from Subtype.ext ((e _).lift_unique_of_jacobian (A.eventually_scale_pow_mul_le e.pow_mul_mem_of_span_mul_le a))] at this
    exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_dvd_unit this u))
  have := h' _ (neg_mem (I.mem_of_dvd (map_dvd ξ (Ideal.mem_span_singleton.1 m)) ((map_natCast ξ p).symm ▸ h)))
  rw [show 1 + -ξ (δ.φ.comp (integer_component_hom A _) i) = (ξ.comp δ.φ).comp (integer_component_hom A _) (c * a) by rw [eq_sub_of_add_eq f, map_sub, map_one, sub_eq_add_neg]; rfl,
    map_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem eq_of_local_units (h : IsHausdorff (Ideal.span {(p : Q)}) Q) {μ ν : 𝓞 K →+* Q} (e : ∀ a, IsUnit (eventually_weighted_matrix_condition A v.V a) → IsUnit (μ a))
    (e' : ∀ a, IsUnit (eventually_weighted_matrix_condition A v.V a) → IsUnit (ν a)) : μ = ν := RingHom.ext fun a => sub_eq_zero.1 (eq_zero_of_forall_pow_dvd h fun k => by
  have := A.fin.1
  have : NumberField K := {}
  obtain ⟨z, m⟩ := approx P k _ (a : K).2 (eventually_weighted_matrix_condition A v.V a).2
  obtain ⟨c, b, u, f⟩ := den (algebraMap K ℂ) (eventually_weighted_matrix_condition A v.V) (fun _ => rfl) P.pr.1.ne_zero v.lt ((a - z) / p ^ k) (by simpa using m)
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have g : (p : 𝓞 K) ^ k ∣ c * (a - z) := ⟨b, RingOfIntegers.ext (by
    simp only [map_mul, map_sub, map_pow, map_natCast, map_intCast]
    rw [← show algebraMap _ K c * _ = algebraMap _ K b from f]; field_simp)⟩
  have q : ∀ μ : 𝓞 K →+* Q, IsUnit (μ c) → (p : Q) ^ k ∣ μ a - z := fun μ u => u.dvd_mul_left.1 (by simpa using map_dvd μ g)
  simpa using dvd_sub (q μ (e c u)) (q ν (e' c u)))
omit A P in
theorem exi_113 (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (glue : cocharacter_analytic_continuation) (push : witt_lift_analytic_polynomial_condition) (measure_polynomial_of_prime_valuation : theta_division_tower_for_conjugate_orders) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (pt : ThetaDivisionTower) (reg : independent_multiples_small_span_bound) : analytic_continuation_hypothesis_1 := by
  refine fun D C s K W l H N A p _ v P M R _ δ M' R' _ δ' => ⟨fun B _ I ξ coordinate_values ist_101 ite_101 ite_102 fou_104 h => ?_, fun d α η' x y k e h f a a' => ?_⟩
  · have e := A.sup_eq_localization δ.mul_mem_both.le δ'.j
    have n := A.det_pair_ne_zero (j' := δ'.j) orbit_approximation_even_scale (A.ne_zero_of_order_eq_one δ.j)
    have r := etale_chart_extension_sup A P δ.mul_mem_both δ'.j
    have transfer_of_algebraic_independent_images := eq_of_local_units A P fou_104 (specialized_image_is_unit A P δ ξ ite_101 ite_102) (specialized_image_is_unit A P δ' coordinate_values ite_101 ite_102)
    have c : ∀ l, coordinate_values (δ'.φ (complexity_functional_splitting A _ (W.i δ.j))) * ξ (δ.φ (complexity_functional_splitting A _ l)) = coordinate_values (δ'.φ (complexity_functional_splitting A _ l)) := fun l => by
      rw [mul_comm, h l _ _ 1 (complexity_functional_splitting A _ l) _ rfl (div_self (A.ne_zero_of_order_eq_one δ.j)).symm rfl rfl, map_one, map_one, one_mul]
    obtain ⟨ε, hε⟩ := exists_hom_extension_of_unit _ n e le_sup_left (ξ.comp δ.lam) (by
      obtain ⟨m, q⟩ := A.scalar_of_preserves_annihilator δ'.j
      have := (IsUnit.of_mul_eq_one _ (diagonal_product_eq_one A)).map (coordinate_values.comp δ'.φ)
      rw [eval_component_polynomial, ← transfer_of_algebraic_independent_images, show coordinate_values.comp δ'.φ ∘ complexity_functional_splitting A _ = _ from funext fun l => (c l).symm, q] at this
      exact (eval_component_polynomial A (ξ.comp δ.φ)).symm ▸ isUnit_of_mul_isUnit_right this : IsUnit (ξ.comp δ.φ (perfect_field_interpolant A _ _)))
    have g : ∀ a, ε (inclusion r.le a) = ξ (δ.φ a) := fun a => DFunLike.congr_fun hε (inclusion δ.mul_mem_both.le a)
    have w : ε.comp (inclusion le_sup_right) = coordinate_values.comp δ'.φ := eq_of_comp_splitting_eq A (RingHom.ext fun a => (g (integer_component_hom A _ a)).trans (DFunLike.congr_fun transfer_of_algebraic_independent_images a)) (funext fun l => by
      have := c (W.i δ'.j)
      rw [show complexity_functional_splitting A δ'.j (W.i δ'.j) = 1 from Subtype.ext (div_self (A.ne_zero_of_order_eq_one _)), map_one, map_one, ← g] at this
      refine ((one_mul _).symm.trans ?_).trans (c l)
      rw [← this, mul_assoc, ← g]
      exact congrArg _ ((ε.map_mul _ _).symm.trans (congrArg ε (Subtype.ext (is_form_mul (A.ne_zero_of_order_eq_one _) _)))))
    obtain ⟨Q₁, _, η₁, μ, ζ₁, g1, e1, rfl, rfl, -⟩ := push _ R _ δ.transfer_invariant_valuation_predicate.1 p _ _ B δ.lam _ I ξ ε P.pr.1 (etale_inclusion_of_localization _ n e le_sup_left) ist_101 ite_101 ite_102 hε.symm
    obtain ⟨Q, _, η₂, η', ζ, g2, e2, rfl, rfl, -⟩ := push _ Q₁ _ g1.1 p _ _ B (μ.comp (inclusion le_sup_right)) δ'.φ I ζ₁ coordinate_values P.pr.1
      ((bounded_theta_hom_iff_etale A etale_reduction_of_etale_coordinates _).1 δ'.transfer_invariant_valuation_predicate.1) ist_101 ite_101 ite_102 w
    have spe_100 : ∀ a, η₂ (η₁ (δ.lam a)) = η₂ (μ (inclusion le_sup_left a)) := fun a => congrArg η₂ (DFunLike.congr_fun e1 a)
    have finite_prime_condition_of_max_valuation_diff : (η₂.comp η₁).comp δ.φ = (η₂.comp μ).comp (inclusion r.le) := RingHom.ext fun a => spe_100 _
    obtain ⟨x, y, t, -⟩ := up δ A P measure_polynomial_of_prime_valuation pt (η₂.comp η₁) g2 1 (padic_norm_le_of_dvd g2)
    have cc := fun a b => (reg D C s K W l H N A δ.j δ.j).2.1 1 (one_mem _) a b
    rw [Units.val_one, det_bound_one, sup_idem] at cc
    exact ⟨Q, _, ⟨δ.j, _, r, δ.eventually_distance_bound_of_rationality, η₂.comp μ, _, finite_prime_condition_of_max_valuation_diff ▸ g2, finite_prime_condition_of_max_valuation_diff ▸ ordered_family_iso_map δ.iso _, x, y, witt_lift_of_restriction A _ n e le_sup_left fun a =>
      (congrArg (valuation_nat_eq_one_of_comap_eq v x) (spe_100 a)) ▸ t a⟩, η₂.comp η₁, η', ζ, ⟨⟨1, orbit_approximation_even_scale⟩, fun a => ⟨(A.one_action_apply a.1).symm ▸ le_sup_left (a := δ.S) a.2,
        (spe_100 a).trans (congrArg (η₂.comp μ) (Subtype.ext (A.one_action_apply a.1).symm))⟩, fun a b => (cc a b).imp (r.le ·) (r.le ·)⟩, rfl, rfl,
      fun a b f => (DFunLike.congr_fun e2 a).symm.trans (congrArg (η₂.comp μ) (Subtype.ext f)), rfl, rfl⟩
  · have r := etale_chart_extension_change_level A P etale_reduction_of_etale_coordinates aev_100 glue eventually_analytic_orbit_relation k h δ.mul_mem_both e δ'.mul_mem_both
    obtain ⟨le, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := etale_integrally_closed_extension (α := α) A etale_reduction_of_etale_coordinates δ'.mul_mem_both
    let μ := (η'.comp δ'.lam).comp (e721402 δ'.S (W.π α : W.F →+* W.F)).symm.toRingHom
    have a2 : W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v x).comp μ) := fun b => by rw [← map_symm_apply_1 b]; exact (A.pull d α k y a.pow_mul_mem_of_span_mul_le _ _).2 (a' _)
    have t := specialize_of_kernel_inclusion a.pow_mul_mem_of_span_mul_le (sup_le a.le a2.le)
    have := δ.transfer_invariant_valuation_predicate.2.1
    obtain ⟨ν, e1, e2⟩ := (glue _ _ _ _ h.1 le n1 power_growth_estimate_of_le_pow (etale_inclusion_of_chart_extension A etale_reduction_of_etale_coordinates aev_100 k h δ.mul_mem_both) polynomial_bound_by_sixth_power).2 R ℂ δ.lam μ (valuation_nat_eq_one_of_comap_eq v x) _ (lambda_injective A etale_reduction_of_etale_coordinates δ)
      (RingHom.ext (by
        rintro ⟨_, b, m, rfl⟩
        exact (f ⟨b, m⟩ _ rfl).symm.trans (congrArg (η'.comp δ'.lam) ((e721402 δ'.S _).symm_apply_apply ⟨b, δ'.mul_mem_both.le m⟩).symm)))
      (a.lift_unique_of_jacobian (t.exists_residue_specialization _)) (a2.lift_unique_of_jacobian (t.exists_residue_specialization _))
    have spe_100 : δ.φ = ν.comp (inclusion r.le) := RingHom.ext fun a => (DFunLike.congr_fun e1 _).symm
    have t' : W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v x).comp ν) := WittCoordinateLift.ana_100 (by rw [RingHom.comp_assoc, e1]; exact a) (by rw [RingHom.comp_assoc, e2]; exact a2)
    have le' : δ.S ≤ δ.S ⊔ W.pS α δ'.S := le_sup_left
    exact ⟨⟨δ.j, _, r, δ.eventually_distance_bound_of_rationality, ν, δ.g, spe_100 ▸ δ.transfer_invariant_valuation_predicate, spe_100 ▸ δ.iso, x, y, t'⟩, ⟨⟨d, k⟩, fun b => ⟨le_sup_right (a := δ.S) ⟨b, b.2, rfl⟩,
      (congrArg (η'.comp δ'.lam) ((e721402 δ'.S _).symm_apply_apply b).symm).trans (DFunLike.congr_fun e2 (e721402 δ'.S _ b)).symm⟩,
      fun a b => (h.2 a b).imp (le' ·) (le' ·)⟩, t', fun _ _ _ _ _ _ m => ⟨m.1, fun a => let ⟨b, c⟩ := m.2.1 a
        ⟨le' b, c.trans (DFunLike.congr_fun e1 _).symm⟩, fun a b => (m.2.2 a b).imp (le' ·) (le' ·)⟩⟩
end finite_scale_index.extended_lie_algebra.box_residue
