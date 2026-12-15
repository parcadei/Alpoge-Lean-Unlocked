import P.BoundedLatticePairs_M92253
import P.ArithmeticAction_M89826

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData has_normalized_inverse_data PeriodIsogenyData point_set_condition bounded_root_coordinate_condition)

section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, PadicComplexValuation p → Prop} {N : ℕ}
theorem eventually_after_finite_extension (h : eventual_valuation_property P) : holds_after_finite_extension fun p v => P p v.V := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p b c V l _ _ => a.2 p b c V l⟩⟩
theorem analytic_parametrization_of_fin_condition (h : EventuallyRingHom R) : holds_after_finite_extension R := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p b c V l l' _ => a.2 p b c V l l'⟩⟩
theorem holds_after_finite_extension_mono (h : holds_after_finite_extension R) (k : ∀ p v, p.Prime → R p v → R' p v) : holds_after_finite_extension R' :=
  h.imp fun _ a => ⟨a.1, a.2.imp fun _ b => ⟨b.1, fun p c d V l l' s => k p _ c (b.2 p c d V l l' s)⟩⟩
theorem finite_extension_of_finite_family {ι : Type} [Finite ι] {R : ι → ∀ p, PadicComplexValuation p → Prop} (h : ∀ i, holds_after_finite_extension (R i)) : holds_after_finite_extension fun p v => ∀ i, R i p v := by
  choose K f N a b using h
  have := Fintype.ofFinite ι
  exact ⟨⨆ i, K i, inferInstance, ∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' s i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l' fun x t => s x (le_iSup K i t)⟩
theorem analytic_parametrization_and (h : holds_after_finite_extension R) (k : holds_after_finite_extension R') : holds_after_finite_extension fun p v => R p v ∧ R' p v :=
  holds_after_finite_extension_mono (finite_extension_of_finite_family (R := fun b : Bool => cond b R R') (Bool.rec k h)) fun _ _ _ a => ⟨a true, a false⟩
theorem analytic_parametrization_not_dvd (h : 0 < N) : holds_after_finite_extension fun p _ => ¬ p ∣ N := ⟨⊥, inferInstance, N, h, fun _ _ b _ _ _ _ => b⟩
theorem eventually_mem_of_algebraic {c : ℂ} (h : c ∈ Alg_100) : holds_after_finite_extension fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine holds_after_finite_extension_mono (analytic_parametrization_not_dvd (Int.natAbs_pos.2 d0)) fun p v hp n => by_contra fun k => ?_
  obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (mt Int.natCast_dvd.1 n)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v.V) (i.smul b).tower_top
  have l := not_le.1 (mt (v.V.valuation_le_one_iff c).1 k)
  have e' : c = a * p * c + y := by
    rw [show (y : ℂ) = _ from hy, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← add_mul]; exact_mod_cast (by rw [e]; simp : c = ((a * p + b * d : ℤ) : ℂ) * c)
  refine (congrArg v.V.valuation e').symm.not_lt (v.V.valuation.map_add_lt ?_ ((v.V.valuation_le_one y).trans_lt l)) |>.elim
  rw [map_mul, map_mul]
  exact mul_lt_of_lt_one_left (one_pos.trans l) (mul_lt_one_of_nonneg_of_lt_one_right ((v.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le v.lt)
theorem eventually_valuation_eq_one_1 {c : ℂ} (h : c ∈ Alg_100) (z : c ≠ 0) : holds_after_finite_extension fun _ v => v.V.valuation c = 1 := holds_after_finite_extension_mono (analytic_parametrization_and (eventually_mem_of_algebraic h) (eventually_mem_of_algebraic (inv_mem h))) fun _ v _ a =>
  ((v.V.valuation_le_one_iff _).2 a.1).antisymm ((inv_le_one₀ (v.V.valuation.pos_iff.2 z)).1 (map_inv₀ v.V.valuation c ▸ (v.V.valuation_le_one_iff _).2 a.2))
theorem eventually_powers_mem_filtration (n : ℕ) (h : 0 < N) : holds_after_finite_extension fun p _ => ∀ j, N ^ j ∈ filtered_action_condition n p :=
  holds_after_finite_extension_mono (analytic_parametrization_not_dvd (N := ∏ l ∈ N.primeFactors, l * Nat.card (GL (Fin n) (ZMod l))) (Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos)) fun _ _ _ k j =>
    ⟨pow_pos h j, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, a.dvd_of_dvd_pow b, h.ne'⟩)))⟩
theorem exists_common_valuation {Q : ℕ → ValuationSubring ℂ → Prop} (h : eventual_valuation_property P) (k : eventual_valuation_property Q) : ∃ p V, P p V ∧ Q p V := by
  obtain ⟨M, a, h⟩ := h
  obtain ⟨N, b, k⟩ := k
  obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (M + N)
  obtain ⟨V, -, c⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (⊥ : Subring ℂ)) (Ideal.span {(p : (⊥ : Subring ℂ))}) fun t => by
    obtain ⟨⟨_, z, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 t).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 hp).not_dvd_one ⟨z, by exact_mod_cast (show (p : ℂ) * z = 1 from congrArg Subtype.val e).symm⟩
  have t : V.valuation p < 1 := V.mem_nonunits_iff.1 (c ⟨p, Ideal.mem_span_singleton_self _, rfl⟩)
  exact ⟨p, V, h p hp (Nat.not_dvd_of_pos_of_lt a (by omega)) V t, k p hp (Nat.not_dvd_of_pos_of_lt b (by omega)) V t⟩
end

section
variable {σ σ' : Type} {V : ValuationSubring ℂ} {F : MvPowerSeries σ ℂ}
theorem coeff_single_one_mul_1 (c : σ) (F G : MvPowerSeries σ ℂ) : coeff (.single c 1) (F * G) =
    constantCoeff F * coeff (.single c 1) G + constantCoeff G * coeff (.single c 1) F := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp [mul_comm]
theorem substitution_const (c : σ) (a : ℂ) : coeff (.single c 1) (C a : MvPowerSeries σ ℂ) = 0 := by
  classical
  rw [coeff_C, ite_eq_right (by simp)]
theorem compatible_lift_iff_mem_range : CompatibleRingLift V F ↔ F ∈ (map V.subtype).range := ⟨fun h => ⟨fun d => ⟨_, h d⟩, rfl⟩, fun ⟨G, e⟩ d => e ▸ (coeff d G).2⟩
theorem compatible_ring_lift_subst [Finite σ] {u : σ → MvPowerSeries σ' ℂ} (h : ∀ b, constantCoeff (u b) = 0) (a : ∀ b, CompatibleRingLift V (u b)) (b : CompatibleRingLift V F) :
    CompatibleRingLift V (subst u F) := by
  obtain ⟨u, rfl⟩ : ∃ u' : σ → MvPowerSeries σ' V, u = fun b => map V.subtype (u' b) := ⟨fun b d => ⟨_, a b d⟩, rfl⟩
  obtain ⟨F, rfl⟩ := compatible_lift_iff_mem_range.1 b
  exact compatible_lift_iff_mem_range.2 ⟨_, map_subst (hasSubst_of_constantCoeff_zero fun b => Subtype.ext (h b)) _⟩
theorem exists_compatible_inverse_of_unit_constant (h : CompatibleRingLift V F) (u : V.valuation (constantCoeff F) = 1) : ∃ G, CompatibleRingLift V G ∧ F * G = 1 := by
  obtain ⟨F, rfl⟩ := compatible_lift_iff_mem_range.1 h
  obtain ⟨G, e⟩ := (isUnit_iff_constantCoeff.2 ((V.valuation_eq_one_iff (constantCoeff F)).2 u)).exists_right_inv
  exact ⟨_, compatible_lift_iff_mem_range.2 ⟨G, rfl⟩, by rw [← map_mul, e, map_one]⟩
theorem exists_common_coordinate_indexing {G : Type} [Group G] {H K : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ g ∈ H, ∃ t ∈ S, t ∈ H ∧ g * t⁻¹ ∈ K) :
    (K ⊓ H).relIndex H ≠ 0 := by
  have := (f.inter_of_left H).to_subtype
  have := Finite.of_surjective (fun t : ↥(S ∩ H) => (QuotientGroup.mk ⟨t.1, t.2.2⟩⁻¹ : H ⧸ K.subgroupOf H)) fun g => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨t, a, b, c⟩ := h _ (inv_mem g.2)
    exact ⟨⟨t, a, b⟩, (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 c)).symm⟩
  rw [Subgroup.inf_relIndex_right]
  exact Subgroup.index_ne_zero_of_finite
def FilteredCoefficientConditions {G G' : Type} [Group G] [Group G'] {n n' : ℕ} (μ : G →* transform_compatible n ℚ) (μ' : G' →* transform_compatible n' ℚ) (φ : Matrix (Fin n) (Fin n') ℚ) (Δ : Subgroup G) :
    Subgroup G' where
  carrier := {g | ∃ η ∈ Δ, μ η * φ = φ * μ' g}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, mul_mem a b, by rw [map_mul, map_mul, Matrix.mul_assoc, f, ← Matrix.mul_assoc, e, Matrix.mul_assoc]⟩
  inv_mem' := fun {g} ⟨η, a, e⟩ => ⟨_, inv_mem a, by
    rw [← Matrix.mul_one (_ * φ), ← map_one μ', ← mul_inv_cancel g, map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc φ, ← e, Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]⟩
end

variable {T T' : CompatibleLevelOperators} {m : T.PadicComplexRealization} {m' : T'.PadicComplexRealization} {V : ValuationSubring ℂ} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {y : T'.X} {f f' : T.R} {t : ℂˣ}
theorem eval_mem_of_generators_mem (h : m.WittCoordinateLift V x) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.mem_valuation_subring_of_is_integral (T.ev x : T.R →+* ℂ) V (m.eval_mem_of_generators_mem_1 h.1) (m.sum_smul_div_pow_mem.1 a).2
theorem weighted_log_prime_bound {B : Subgroup T.G} (h : A ≤ B) (a : f ∈ m.B V B) : f ∈ m.B V A := m.sum_smul_div_pow_mem.2 ((m.sum_smul_div_pow_mem.1 a).imp_left fun b g k => b g (h k))
theorem eval_chart_coordinate (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.map_zeta_ratio_inv_action i t x).trans (by rw [pow_one])
theorem valuation_eval_smul_unit (h : T.ideal_tuple_condition j f) (v : V.valuation t.1 = 1) (x : T.X) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) :=
  (congrArg _ (h t x)).trans (by rw [map_mul, map_pow, v, one_pow, one_mul])
theorem exists_smul_projective_repr (h : m.WittCoordinateLift V x) (v : V.valuation t.1 = 1) : m.WittCoordinateLift V (t • x) := ⟨fun i => (V.valuation_le_one_iff _).1
  ((valuation_eval_smul_unit (m.map_zeta_ratio_inv_action i) v x).trans_le ((V.valuation_le_one_iff _).2 (h.1 i))), h.2.imp fun c k => ⟨k.1, (valuation_eval_smul_unit (m.monomial_degree_condition c) v x).trans k.2⟩⟩
theorem ultrametric_theta_torsion_criterion {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 (by rintro rfl; exact m.common_positive_degree.1.ne (by simpa using m.common_positive_degree.2 _ k))
theorem ne_zero_of_order_eq_one (m : T.PadicComplexRealization) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, k, n⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1; (ultrametric_theta_torsion_criterion k).imp n
theorem ratio_range_smul (h : m.WittCoordinateLift V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := ultrametric_theta_torsion_criterion k
  refine ⟨i, ((V.valuation_le_one_iff _).2 (h.1 i)).antisymm (not_lt.1 fun l => u.not_lt ?_)⟩
  rw [PadicComplexRealization.compare_compatible_matrix_images, ← Finsupp.mul_prod_erase c i _ r, map_mul, map_mul, map_pow, map_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le l (Finsupp.mem_support_iff.1 r))
    ((V.valuation_le_one_iff _).2 (m.eval_mem_of_generators_mem_1 (K := ⊤) h.1 _ (m.mem_submonoid_of_conjugate_period_lattice V _)))
theorem dyadic_tail_sum_le_sq (h : m.WittCoordinateLift V x) {s : ℂ} (k : ∀ i, s * T.ev x (m.z i) ∈ V) : V.valuation s ≤ 1 := by
  obtain ⟨i, u⟩ := ratio_range_smul h
  have := (V.valuation_le_one_iff _).2 (k i)
  rwa [map_mul, u, mul_one] at this
theorem exists_normalized_scalar (h : m.WittCoordinateLift V x) (k : m.WittCoordinateLift V (t • x)) : V.valuation t.1 = 1 := (dyadic_tail_sum_le_sq h fun i => eval_chart_coordinate t x i ▸ k.1 i).antisymm
  ((inv_le_one₀ (V.valuation.pos_iff.2 t.ne_zero)).1 (map_inv₀ V.valuation t.1 ▸ dyadic_tail_sum_le_sq k fun i => by
    rw [eval_chart_coordinate, inv_mul_cancel_left₀ t.ne_zero]; exact h.1 i))
theorem exists_finite_valuation_cover_2 (h : m.theta_family_condition V) (x : T.X) : ∃ t : ℂˣ, m.WittCoordinateLift V (t • x) := by
  obtain ⟨i₀, n⟩ := ne_zero_of_order_eq_one m x
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q := (V.valuation.pos_iff.2 n).trans_le (l i₀ (Finset.mem_univ _))
  have q' := V.valuation.pos_iff.1 q
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [eval_chart_coordinate, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, eval_chart_coordinate, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (m.eval_mem_of_generators_mem_1 a _ (b c).2)) zero_le
    (((V.valuation_le_one_iff _).2 (m.eval_mem_of_generators_mem_1 (K := ⊤) a _ (m.mem_submonoid_of_conjugate_period_lattice V _))).lt_of_ne fun z => k ⟨c, u, z⟩)
theorem exists_intermediate_field_with_indep_generators (h : m.cartier_image_condition Alg_100 x) (f : T.R) : T.ev x f ∈ Alg_100 := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ Alg_100 := m.generated_subring_le (S := Alg_100.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show T.ev x _ ∈ Alg_100 from (T.ev x).commutes c ▸ c.2) h
  have : IsIntegral Alg_100 (T.ev x f) := (m.is_integral_over_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict Alg_100 fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ this)
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (u0 : threshold_subspace_1) (G : PairedRepresentationBounds m V p) {I τ} (c : valuation_relation_condition m V x I τ) {γ : ℂ → T.X} (e : γ 0 = x)
    (h : ∀ j f, T.ideal_tuple_condition j f → DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0) (f : T.R) :
    deriv (fun s => T.ev (γ s) f) 0 = ∑ b, coeff (.single b 1) (τ f) * deriv (fun s => T.ev (γ s) (m.z (I b))) 0 := by
  classical
  have d : ∀ f, DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0 := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.transfer_invariant_valuation_predicate f
    simp only [map_sum]
    exact .fun_sum fun j _ => h j _ (a j)
  obtain ⟨a, k, u⟩ := c.2.1
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev x : T.R →+* ℂ)
  obtain ⟨N, z⟩ := (u0 T m V p G a k I ℂ).1 (AddMonoidHom.mk' (fun f => deriv (fun s => T.ev (γ s) f) 0 -
    ∑ b, coeff (.single b 1) (τ f) * deriv (fun s => T.ev (γ s) (m.z (I b))) 0) fun f g => by
      simp only [map_add, deriv_fun_add (d f) (d g), add_mul, Finset.sum_add_distrib]; ring) (fun f g => by
      show _ - _ = T.ev x f * (_ - _) + T.ev x g * (_ - _)
      simp only [map_mul, deriv_fun_mul (d f) (d g), coeff_single_one_mul_1, c.2.2.1, e, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring)
    (fun a => by
      show (_ - _ : ℂ) = 0
      simp only [AlgHom.commutes, deriv_const, show algebraMap Alg_100 (ZeroFreePolydisc T ℂ) a = C (algebraMap Alg_100 ℂ a) from rfl, substitution_const]; simp)
    (fun b => by
      show (_ - _ : ℂ) = 0
      simp [c.2.2.2, substitution_const, coeff_X, Finsupp.single_left_inj]) f
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left fun t => by simp [pow_eq_zero_iff'.1 ((map_pow (T.ev x) _ N).symm.trans t)] at u)

variable (L : SeparatingLevelCoordinates T T')
theorem eval_lift_eq_eval_smul {a} (e : t.1 = L.s a y) (f : T.R) : T'.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, b, rfl⟩ := T.transfer_invariant_valuation_predicate f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [(L.ev.2 a j _ (b j)).2, ← e]; exact (b j t _).symm
variable (sub : parabolic_automorphism_condition) (inj : ratio_data_of_finite_fiber_images) (G : PairedRepresentationBounds m V p) (b : ∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m'.B V ⊥)
  (q : ∀ y, m'.WittCoordinateLift V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.WittCoordinateLift V (t • L.l y)) (compatible_lift_of_unit_eval : ∀ a i y I τ, valuation_relation_condition m' V y I τ → CompatibleRingLift V (τ (L.lam a (m.z i))))
include sub inj G q compatible_lift_of_unit_eval
theorem compatible_lift_of_valuation_relation (d : T.ideal_tuple_condition j f) (h : ∀ y I τ, valuation_relation_condition m V y I τ → CompatibleRingLift V (τ f)) (a) {I τ} (c : valuation_relation_condition m' V y I τ) : CompatibleRingLift V (τ (L.lam a f)) := by
  obtain ⟨a₀, t, e, k⟩ := q y c.1
  obtain ⟨I₀, τ₀, c₀⟩ := (inj T m V p G _).1 k
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := c₀.2.1
  have c0 : ∀ f, constantCoeff (τ (L.lam a₀ f)) = T.ev (t • L.l y) f := fun f => (c.2.2.1 _).trans (eval_lift_eq_eval_smul L e f)
  have s : CompatibleRingLift V (τ (L.lam a₀ f)) := Eq.mpr (congrArg (CompatibleRingLift V) (sub T m V p G u u1 _ I₀ τ₀ (fun z => by simp [z] at mem_subfield_of_algebraic_sequence) c₀.2.2 _ (τ.comp (L.lam a₀)) c0 f))
    (compatible_ring_lift_subst (fun b => (map_sub _ _ _).trans (sub_eq_zero.2 (c0 _))) (fun b => compatible_lift_iff_mem_range.2 (sub_mem (compatible_lift_iff_mem_range.1 (compatible_lift_of_unit_eval _ _ _ _ _ c)) ⟨C ⟨_, k.1 _⟩, map_C _ _⟩))
      (h _ _ _ c₀))
  obtain ⟨i, r⟩ := ratio_range_smul k
  obtain ⟨F, constraint_indicator_product, joint_observable_filtration⟩ := exists_compatible_inverse_of_unit_constant (compatible_lift_of_unit_eval a₀ i _ _ _ c) (c0 _ ▸ r)
  have w : L.lam a f * L.lam a₀ (m.z i) ^ j = L.lam a₀ f * L.lam a (m.z i) ^ j := eq_of_agree_on_eigenvectors fun y => by
    simp only [map_mul, map_pow, (L.ev.2 _ j f d).2, (L.ev.2 _ 1 _ (m.map_zeta_ratio_inv_action i)).2]; ring
  rw [← mul_one (τ _), ← one_pow (M := ZeroFreePolydisc T' ℂ) j, ← joint_observable_filtration, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, w, map_mul, map_pow]
  exact compatible_lift_iff_mem_range.2 (mul_mem (mul_mem (compatible_lift_iff_mem_range.1 s) (pow_mem (compatible_lift_iff_mem_range.1 (compatible_lift_of_unit_eval _ _ _ _ _ c)) j)) (pow_mem (compatible_lift_iff_mem_range.1 constraint_indicator_product) j))
include b
theorem aeval_zero_of_universal_vanishing (parabolic_continuation : differential_height_valuation_extension) (G' : PairedRepresentationBounds m' V p) {Δ₁ Δ' : Subgroup T'.G} (K : preserves_product_and_polynomial m V Δ) (base_bound_of_witness : m.WittCoordinateLift V x) (K' : preserves_product_and_polynomial m' V Δ₁) (le : m'.Γ ≤ Δ₁)
    (filtered_coefficient_height_estimate : m'.WittCoordinateLift V y) (exi_145 : polynomial_ideal_point_set_condition m' V Δ₁ y) (cp : m'.theta_family_condition V) (ry : m'.cartier_image_condition Alg_100 y) (reindex_sigma_of_admissible : (Δ' ⊓ Δ₁).relIndex Δ₁ ≠ 0)
    (eq : ∀ η' ∈ Δ', ∃ η ∈ Δ, ∀ t : ℂˣ, ∃ u : ℂˣ, L.l (t • η' • y) = u • η • x) (a : f ∈ m.B V ⊥) (a' : f' ∈ m.B V ⊥) (d : T.ideal_tuple_condition j f)
    (d' : T.ideal_tuple_condition j' f') (h : ∀ y I τ, valuation_relation_condition m V y I τ → CompatibleRingLift V (τ f) ∧ CompatibleRingLift V (τ f')) (exists_computable_phase_bound : padic_matrix_polynomial_condition V Δ x (f * f')) :
    (∀ a, lie_index_condition m' V (L.lam a f)) ∨ ∀ a, lie_index_condition m' V (L.lam a f') := by
  refine forall_or_right.1 fun i => forall_or_left.1 fun i' => ((parabolic_continuation T' m' V p G').2 Δ₁ y K' le filtered_coefficient_height_estimate exi_145).2 cp ry _ reindex_sigma_of_admissible _ (b i f a) _ (b i' f' a')
    (fun y I τ c _ => ⟨compatible_lift_of_valuation_relation L sub inj G q compatible_lift_of_unit_eval d (fun y I τ c => (h y I τ c).1) i c, compatible_lift_of_valuation_relation L sub inj G q compatible_lift_of_unit_eval d' (fun y I τ c => (h y I τ c).2) i' c⟩)
    fun η' k t v => ?_
  obtain ⟨η, k', e⟩ := eq η' k.1
  obtain ⟨u, e⟩ := e t
  have r := exists_smul_projective_repr (((K' η' k.2).1.2 y).2 filtered_coefficient_height_estimate) v
  generalize t • η' • y = y at e r
  obtain ⟨-, t, -, s⟩ := q y r
  have w : ∀ i j f, T.ideal_tuple_condition j f → T'.ev y (L.lam i f) = (L.s i y / t) ^ j * T.ev (t • L.l y) f := fun i j f d => by
    rw [(L.ev.2 i j f d).2, show T.ev (t • L.l y) f = _ from d t _, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ t.ne_zero]
  have w' : ∀ i j, V.valuation ((L.s i y / t) ^ j) ≤ 1 := fun i j => (map_pow _ _ _).trans_le (pow_le_one₀ zero_le (dyadic_tail_sum_le_sq s fun k => by
    simpa only [w i 1 _ (m.map_zeta_ratio_inv_action k), pow_one] using eval_mem_of_generators_mem r (b i _ (m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart V k)))))
  rw [map_mul, w i j f d, w i' j' f' d', mul_mul_mul_comm, ← map_mul, map_mul, map_mul]
  rw [e, smul_smul] at s ⊢
  exact mul_lt_one_of_nonneg_of_lt_one_right (mul_le_one' (w' _ _) (w' _ _)) zero_le (exists_computable_phase_bound η k' _ (exists_normalized_scalar (((K η k').1.2 x).2 base_bound_of_witness) s))

end finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
