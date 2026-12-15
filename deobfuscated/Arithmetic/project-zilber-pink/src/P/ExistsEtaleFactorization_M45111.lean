import P.ExistsBoundedConjugateFields_M32041
import P.ExistsUniquePowerSeriesLift_M99726

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T finite_scale_index.IntegralValuations MvPowerSeries
variable {σ : Type} {V : ValuationSubring ℂ} {p : ℕ}

local instance {k : Type} [Field k] : IsDomain (MvPowerSeries σ k) := NoZeroDivisors.to_isDomain _
abbrev evaluation_pair_mem_relation (σ : Type) := Algebra.adjoin ℤ (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ ℂ))
theorem tensor_map_left_injective {O k : Type} [CommRing O] [CommRing k] {j : O →+* k} (i : Function.Injective j) : Function.Injective (map (σ := σ) j) :=
  fun _ _ q => MvPowerSeries.ext fun m => i (congrArg (coeff m) q)
theorem exists_finite_coeff_fixed_set (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) {φ : MvPowerSeries σ ℂ} (h : IsAlgebraic (evaluation_pair_mem_relation σ) φ) : (∀ a, IsAlgebraic ℚ (coeff a φ)) ∧
    ∃ s : Finset ℂ, ∀ g : ℂ ≃+* ℂ, (∀ a ∈ s, IsAlgebraic ℚ a → g a = a) → ∀ a, g (coeff a φ) = coeff a φ := by
  classical
  obtain ⟨P, p0, e⟩ := h
  have definable_coordinate_bounds : ∀ g : ℂ ≃+* ℂ, map g.toRingHom φ ∈ P.rootSet (MvPowerSeries σ ℂ) := fun g => by
    have c : ∀ a ∈ evaluation_pair_mem_relation σ, map g.toRingHom a = a := fun a q => by
      induction q using Algebra.adjoin_induction with
      | mem a q => obtain ⟨i, rfl⟩ := q; exact map_X _ i
      | algebraMap n => simp
      | add a b _ _ i j => rw [map_add, i, j]
      | mul a b _ _ i j => rw [map_mul, i, j]
    refine Polynomial.mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0, ?_⟩
    have := congrArg (map g.toRingHom) e
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, show (map g.toRingHom).comp (algebraMap (evaluation_pair_mem_relation σ) _) = algebraMap (evaluation_pair_mem_relation σ) _ from
      RingHom.ext fun a => c a a.2] at this
  have group_action_of_lie_data := P.rootSet_finite (MvPowerSeries σ ℂ)
  have al : ∀ a, IsAlgebraic ℚ (coeff a φ) := fun a => is_algebraic_of_mul_le_span_pow weighted_projectors_mul_inverse (group_action_of_lie_data.image (coeff a)).countable fun g _ => ⟨_, definable_coordinate_bounds g, coeff_map _ a φ⟩
  choose d hd using fun ψ : MvPowerSeries σ ℂ => show ∃ d, coeff d ψ = coeff d φ → ψ = φ by
    by_contra! c; exact (c 0).2 (MvPowerSeries.ext fun d => (c d).1)
  exact ⟨al, group_action_of_lie_data.toFinset.image fun ψ => coeff (d ψ) φ, fun g f a => (coeff_map g.toRingHom a φ).symm.trans (congrArg (coeff a)
    (hd _ ((coeff_map _ _ φ).trans (f _ (Finset.mem_image_of_mem (fun ψ => coeff (d ψ) φ) (group_action_of_lie_data.mem_toFinset.2 (definable_coordinate_bounds g))) (al _)))))⟩
theorem van_200 (hp : p.Prime) (h : V.valuation p < 1) (k : IntermediateField ℚ ℂ) [NumberField k] : ∃ π ∈ k, π ≠ 0 ∧ V.valuation π < 1 ∧
    ∀ a, IsAlgebraic ℚ a → (∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a) → V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  obtain ⟨π, exists_integral_regular_representation, p0, p1, hπ⟩ := eventually_norm_sub_fderiv_le_second_variable hp V h k
  refine ⟨π, exists_integral_regular_representation, p0, p1, fun a al f lt => not_lt.1 fun c => ?_⟩
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  obtain ⟨g, i, -, ne⟩ := SiegelGeometry.ArithmeticMatrixTheory.derivation_of_leibniz_1 k (SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem SiegelGeometry.F.siegel_zilber_pink_height_bound_1) V hp.ne_zero h al fun b m e => by
    obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
    rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
    rw [← e, e', ← not_le] at c
    exact c (by simpa using zpow_le_zpow_right_of_le_one₀ z p1.le (show 1 ≤ t from lt))
  exact ne (f g i)
theorem exists_etale_factorization_1 (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (hp : p.Prime) (h : V.valuation p < 1) {R : Type} [CommRing R] [Algebra Alg_100 R]
    (τ τ' : R →ₐ[Alg_100] MvPowerSeries σ ℂ) (y : ∀ i, ∃ y, τ y = .X i ∧ τ' y = .X i)
    (al : ∀ b, IsAlgebraic (evaluation_pair_mem_relation σ) (τ b) ∧ IsAlgebraic (evaluation_pair_mem_relation σ) (τ' b)) (successor_submodule_condition : ∀ b, CompatibleRingLift V (τ b) → CompatibleRingLift V (τ' b) → WeightedIrreducibilityBounds V (τ' b - τ b))
    (b : R) (i : CompatibleRingLift V (τ b)) (i' : CompatibleRingLift V (τ' b)) : τ' b = τ b := by
  classical
  obtain ⟨a1, s, f⟩ := exists_finite_coeff_fixed_set weighted_projectors_mul_inverse (al b).1
  obtain ⟨a2, s', f'⟩ := exists_finite_coeff_fixed_set weighted_projectors_mul_inverse (al b).2
  obtain ⟨k, _, hk⟩ := exists_bounded_conjugate_fields (s ∪ s')
  obtain ⟨π, exists_integral_regular_representation, p0, p1, hπ⟩ := van_200 hp h k
  have pa := SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 k exists_integral_regular_representation
  obtain ⟨Λ, mem⟩ : ∃ Λ : Subfield ℂ, ∀ a, a ∈ Λ ↔ IsAlgebraic ℚ a ∧ ∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a :=
    ⟨Alg_100.toSubfield ⊓ ⨅ g : {g : ℂ ≃+* ℂ // ∀ b ∈ k, g b = b}, g.1.toRingHom.eqLocusField (.id ℂ), fun a =>
      and_congr mem_algebraicClosure_iff (Subfield.mem_iInf.trans Subtype.forall)⟩
  let O := V.toSubring ⊓ Λ.toSubring
  let ρ := (IsLocalRing.residue V).comp (O.subtype.codRestrict V fun a => a.2.1)
  have tendsto_inv_pow_at_top_zero : ∀ a, ρ a = 0 ↔ V.valuation a.1 < 1 := fun a => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have pl := (mem π).2 ⟨pa, fun g q => q π exists_integral_regular_representation⟩
  haveI := Fact.mk hp
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast ρ p).symm.trans ((tendsto_inv_pow_at_top_zero _).2 h))
  have weighted_polynomial_degree := tensor_map_left_injective (σ := σ) O.subtype_injective
  have key := fun N => analytic_coordinate_estimate (p := p) ρ (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩) (fun z => p0 (congrArg Subtype.val z))
    (fun a => (tendsto_inv_pow_at_top_zero a).trans ⟨fun l => ⟨⟨a / π, (V.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (hπ a ((mem _).1 a.2.2).1 ((mem _).1 a.2.2).2 l) zero_le), Λ.div_mem a.2.2 pl⟩,
      Subtype.ext (mul_div_cancel₀ _ p0).symm⟩, by
        rintro ⟨c, rfl⟩
        exact (map_mul V.valuation π c).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le p1 ((V.valuation_le_one_iff _).2 c.2.1))⟩)
    ((τ.toRingHom.prod τ'.toRingHom).range.comap ((map O.subtype).prodMap (map O.subtype)))
    (fun i => (y i).imp fun _ e => Prod.ext (e.1.trans (map_X O.subtype i).symm) (e.2.trans (map_X O.subtype i).symm)) (fun a b ⟨c, e⟩ => by
      have k : ∀ (t : R →ₐ[Alg_100] MvPowerSeries σ ℂ) a, t c = map O.subtype (C ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩ * a) →
          t ((⟨π, mem_algebraicClosure_iff.2 pa⟩ : Alg_100)⁻¹ • c) = map O.subtype a := fun t a e => by
        rw [map_smul, inv_smul_eq_iff₀ fun z => p0 (congrArg Subtype.val z), e, map_mul, map_C, Algebra.smul_def]; rfl
      exact ⟨_, Prod.ext (k τ a (congrArg Prod.fst e)) (k τ' b (congrArg Prod.snd e))⟩) (fun t ⟨c, e⟩ => by
      have e1 : τ c = map O.subtype t.1 := congrArg Prod.fst e
      have e2 : τ' c = map O.subtype t.2 := congrArg Prod.snd e
      have := successor_submodule_condition c (fun a => e1 ▸ (coeff a t.1).2.1) fun a => e2 ▸ (coeff a t.2).2.1
      rw [e1, e2, ← map_sub] at this
      rw [← sub_eq_zero, ← map_sub]
      exact MvPowerSeries.ext fun a => (tendsto_inv_pow_at_top_zero _).2 (this a)) (fun t ⟨c, e⟩ => by
      by_contra! q
      exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun f z => by_contra fun n => q f n (weighted_polynomial_degree (by
        rw [map_aeval_option, map_zero, ← show τ c = map O.subtype t.1 from congrArg Prod.fst e]; exact z)))).2 (al c).1) N
    (fun a => ⟨_, i a, (mem _).2 ⟨a1 a, fun g q => f g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩,
      fun a => ⟨_, i' a, (mem _).2 ⟨a2 a, fun g q => f' g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩) ⟨b, rfl⟩
  refine MvPowerSeries.ext fun a => by_contra fun n => ?_
  obtain ⟨N, l⟩ := embedding_norm_bound_of_galois_bounds hp V h ((a2 a).sub (a1 a)) pa (sub_ne_zero.2 n) p1
  obtain ⟨η, e⟩ := key N
  rw [← map_pow] at e
  rw [show coeff a (τ' b) - coeff a (τ b) = π ^ N * (coeff a η).1 from congrArg Subtype.val ((congrArg (coeff a) e).trans
    (coeff_C_mul a η _)), map_mul, map_pow] at l
  exact l.not_ge (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (coeff a η).2.1))

variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {K : IntermediateField ℚ ℂ} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {A : Subgroup T.G} {x : T.X}
  {I : Fin (T.n + 1) → m.κ} {τ : T.R →ₐ[Alg_100] MvPowerSeries (Fin T.n) ℂ}
theorem smod_iff_pow_dvd_sub (φ : MvPowerSeries σ V) : map (IsLocalRing.residue V) φ = 0 ↔ WeightedIrreducibilityBounds V (map V.subtype φ) :=
  MvPowerSeries.ext_iff.trans (forall_congr' fun _ => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _))
theorem valuation_lt_one_iff_weighted_bounds (V : ValuationSubring ℂ) (τ : T.R →ₐ[Alg_100] MvPowerSeries σ ℂ) : ∃ w : ValuationSubring T.Ω, ∀ f, CompatibleRingLift V (τ f) →
    T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ WeightedIrreducibilityBounds V (τ f)) := by
  obtain ⟨t, e⟩ := exists_lift_of_range_subset_1 (tensor_map_left_injective V.subtype_injective) (τ.toRingHom.comp ((map V.subtype).range.comap τ.toRingHom).subtype) fun a => a.2
  haveI := RingHom.ker_isPrime ((map (IsLocalRing.residue V)).comp t)
  obtain ⟨w, u⟩ := exists_alg_closed_valuation_extension (f := T.ι.comp ((map V.subtype).range.comap τ.toRingHom).subtype) (local_inclusion_injective.comp Subtype.val_injective)
    (RingHom.ker ((map (IsLocalRing.residue V)).comp t))
  exact ⟨w, fun f i => (u ⟨f, fun a => ⟨_, i a⟩, rfl⟩).imp_right (·.trans ((smod_iff_pow_dvd_sub _).trans (by rw [e]; rfl)))⟩
theorem eq_sum_polynomial_coefficients (f : T.R) : f = ∑ j ∈ Finset.range ((T.recursive_weight_bound f).natDegree + 1), (T.recursive_weight_bound f).coeff j := by
  simpa [Polynomial.eval_eq_sum_range] using (weight_polynomial_eval_one f).symm
variable (h : m.Num_100 V K π s p) (c : m.WittCoordinateLift V x) (u : V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1)
  (ty : T.DifferentialTaylorMap x (m.z (I 0)) (fun b => m.z (I b.succ)) τ)
include h c u
theorem etale_coordinate_chart_1 : ∃ a : m.A V ⊤, V.valuation (T.ev x a.1) = 1 ∧ ((algebraMap (m.A V ⊤) (Localization.Away a)).comp
    (MvPolynomial.eval₂Hom (Subring.inclusion (m.truncated_cubic_coefficient_le V)) fun b => ⟨_, m.coordinate_mem_of_irreducible_chart V (I b)⟩)).Etale :=
  let ⟨d, k, v⟩ := c.2
  ⟨⟨_, mul_mem (m.mem_submonoid_of_conjugate_period_lattice V d) (mul_mem (m.coordinate_mem_of_irreducible_chart V _) (m.subspace_le_top_image (h.gen.1 I)))⟩, by rw [map_mul, map_mul V.valuation, v, u, one_mul],
    h.exists_unique_adic_variable_lift ⊤ le_top d k I _ _ _ rfl fun _ => rfl⟩
theorem valuation_eval_initial_eq_one : V.valuation (T.ev x (m.z (I 0))) = 1 := (SiegelGeometry.ArithmeticMatrixTheory.valuation_eq_one_of_mul _ ((V.valuation_le_one_iff _).2 (c.1 _))
  ((V.valuation_le_one_iff _).2 (m.eval_mem_of_generators_mem_1 c.1 _ (h.gen.1 I))) (map_mul (T.ev x) _ _ ▸ u)).1
include ty
theorem algebraic_coordinate_image (r : m.cartier_image_condition Alg_100 x) (f : T.R) : IsAlgebraic (evaluation_pair_mem_relation (Fin T.n)) (τ f) := by
  obtain ⟨a, v, e⟩ := etale_coordinate_chart_1 h c u
  let U := Subalgebra.algebraicClosure (evaluation_pair_mem_relation (Fin T.n)) (MvPowerSeries (Fin T.n) ℂ)
  haveI := charZero_of_injective_ringHom (C_injective (σ := Fin T.n) (R := ℂ))
  have k : ∀ a ∈ Alg_100, C a ∈ U := fun a q => show IsAlgebraic (evaluation_pair_mem_relation (Fin T.n)) (algebraMap ℂ (MvPowerSeries (Fin T.n) ℂ) a) from
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 q)).algebraMap.extendScalars (RingHom.injective_int _)
  have k' : ∀ a : Alg_100, τ (algebraMap Alg_100 T.R a) ∈ U := fun a => by rw [AlgHom.commutes]; exact k a a.2
  have := invariant_analytic_descent (S₀ := evaluation_pair_mem_relation (Fin T.n)) e (τ.toRingHom.comp (m.A V ⊤).subtype) (fun z => by
    rw [← ty.1, show τ a.1 = 0 from z] at v; simp at v) fun P => show _ ∈ U by
      induction P using MvPolynomial.induction_on with
      | C a => obtain ⟨_, a, q, rfl⟩ := a; rw [MvPolynomial.eval₂Hom_C]; exact k' a
      | add a b i j => simpa only [map_add] using add_mem i j
      | mul_X a i j =>
        rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
        refine mul_mem j (show τ (m.z (I i)) ∈ U from i.cases (ty.2.1 ▸ k _ (r _)) fun b => ?_)
        rw [ty.2.2 b]
        exact add_mem (k _ (r _)) (U.algebraMap_mem ⟨_, Algebra.subset_adjoin ⟨b, rfl⟩⟩)
  haveI ia := (Subalgebra.isAlgebraic_iff U).1 fun _ => id
  exact ((m.is_integral_over_top f).map_of_comp_eq (T := U) ((τ.toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict U fun a => m.generated_subring_le
    (S := U.toSubring.comap τ.toRingHom) (fun a _ => k' a) (fun i => this ⟨_, m.coordinate_mem_of_irreducible_chart V i⟩) a.2) τ.toRingHom rfl).trans_isAlgebraic _
theorem valuation_lt_one_iff_coeff_bounds (hp : p.Prime) (le : A ≤ m.Γ) (compatible_lift_of_unit_eval : ∀ f ∈ m.B V A, CompatibleRingLift V (τ f)) : ∃ w, m.ValuationIntegralityCriterion V w ∧ ∀ b ∈ m.B V A,
    w.valuation (T.ι b) < 1 ↔ ∀ j, WeightedIrreducibilityBounds V (τ ((T.recursive_weight_bound b).coeff j)) := by
  obtain ⟨a, v, e⟩ := etale_coordinate_chart_1 h c u
  obtain ⟨t, exists_unique_adic_variable_lift⟩ := exists_lift_of_range_subset_1 (tensor_map_left_injective V.subtype_injective) (τ.toRingHom.comp (m.B V A).subtype) fun b => ⟨fun a => ⟨_, compatible_lift_of_unit_eval _ b.2 a⟩, rfl⟩
  obtain ⟨γ, eg⟩ := exists_lift_of_range_subset_1 (j := Polynomial.mapRingHom (m.B V A).subtype) (Polynomial.map_injective _ Subtype.val_injective)
    ((T.recursive_weight_bound : T.R →+* _).comp (m.B V A).subtype) fun b => (Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, coeff_recursive_weight_mem b.2 j⟩, rfl⟩
  obtain ⟨χ, aeval_tower_eq_eval_map⟩ : ∃ χ : m.B V A →+* Polynomial (MvPowerSeries (Fin T.n) (IsLocalRing.ResidueField V)), ∀ b j β,
      map V.subtype β = τ ((T.recursive_weight_bound b.1).coeff j) → (χ b).coeff j = map (IsLocalRing.residue V) β :=
    ⟨(Polynomial.mapRingHom ((map (IsLocalRing.residue V)).comp t)).comp γ, fun b j β q => (Polynomial.coeff_map _ j).trans (congrArg
      (map (IsLocalRing.residue V)) (tensor_map_left_injective V.subtype_injective ((exists_unique_adic_variable_lift _).trans ((congrArg τ ((Polynomial.coeff_map _ j).symm.trans
        (congrArg (·.coeff j) (eg b)))).trans q.symm))))⟩
  have com_109 : ∀ b, χ b = 0 ↔ ∀ j, WeightedIrreducibilityBounds V (τ ((T.recursive_weight_bound b.1).coeff j)) := fun b => Polynomial.ext_iff.trans (forall_congr' fun j => by
    rw [aeval_tower_eq_eval_map b j _ (exists_unique_adic_variable_lift ⟨_, coeff_recursive_weight_mem b.2 j⟩), Polynomial.coeff_zero, smod_iff_pow_dvd_sub, exists_unique_adic_variable_lift]; rfl)
  have shifted_commutator_sandwich_eq_zero : ∀ b q j β, T.ideal_tuple_condition j b → map V.subtype β = τ b → χ ⟨b, q⟩ = .monomial j (map (IsLocalRing.residue V) β) := fun b q j β d e =>
    Polynomial.ext fun i => by
      rw [Polynomial.coeff_monomial, aeval_tower_eq_eval_map _ i (if j = i then β else 0) (by rw [weight_eq_monomial d, Polynomial.coeff_monomial]; split_ifs <;> simp [e])]
      split_ifs <;> simp
  let ψ := χ.comp (Subring.inclusion (m.top_bound_le_subgroup_bound le))
  have mul_106 : ∀ a, ψ a = χ ⟨a.1, m.top_bound_le_subgroup_bound le a.2⟩ := fun a => congrArg χ (filtration_inf_bound _ a)
  haveI := RingHom.ker_isPrime χ
  haveI := RingHom.ker_isPrime ψ
  haveI := h.linear_dependence_of_minpoly_degree_bound
  let φ := ((T.ev x : T.R →+* ℂ).comp (T.algebraic_relation_of_cofinite_specializations V ⊤).subtype).codRestrict V fun a => m.eval_mem_of_generators_mem_1 c.1 _ (m.truncated_cubic_coefficient_le V a.2)
  have tendsto_inv_pow_at_top_zero : ∀ a : V, IsLocalRing.residue V a = 0 ↔ V.valuation a.1 < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have q := finite_type_of_open_fiber_point e (m.map_aeval_eq_zero_of_ker_le V ⊤) (RingHom.ker ψ) (h.chart_bound_le_of_column_choice hp _ (by
      rw [RingHom.mem_ker, map_natCast, ← map_natCast ((Polynomial.C.comp C).comp (IsLocalRing.residue V)), RingHom.comp_apply,
        (tendsto_inv_pow_at_top_zero p).2 h.derivation_of_leibniz_1.1, map_zero])) (fun z => by
      rw [eq_sum_polynomial_coefficients a.1, map_sum] at v
      exact (Valuation.map_sum_lt _ one_ne_zero fun j _ => ty.1 _ ▸ (com_109 _).1 ((mul_106 a).symm.trans z) j 0).ne v) fun P z => by
    rw [P.as_sum, map_sum]
    refine sum_mem fun d _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    have := (tendsto_inv_pow_at_top_zero _).1 (power_series_hom_constants ((IsLocalRing.residue V).comp φ) (fun b => IsLocalRing.residue V ⟨_, c.1 (I b)⟩)
      (mt (tendsto_inv_pow_at_top_zero _).1 (valuation_eval_initial_eq_one h c u).not_lt) (ψ.comp _) (by
        rintro ⟨_, a, q, rfl⟩
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, filtration_inf_bound, mul_106, shifted_commutator_sandwich_eq_zero _ _ 0 (C (φ ⟨_, a, q, rfl⟩)) (algebra_map_mem_level_zero a) (by
          rw [map_C, AlgHom.commutes]; exact congrArg C ((T.ev x).commutes a)), map_C]; rfl)
      (by rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mul_106, shifted_commutator_sandwich_eq_zero _ _ 1 (C ⟨_, c.1 (I 0)⟩) (m.map_zeta_ratio_inv_action _) (by rw [map_C, ty.2.1]; rfl), map_C])
      (fun b => by
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', mul_106, shifted_commutator_sandwich_eq_zero _ _ 1 (C ⟨_, c.1 (I b.succ)⟩ + .X b) (m.map_zeta_ratio_inv_action _) (by
          rw [map_add, map_C, map_X, ty.2.2 b]; rfl), map_add, map_C, map_X]) z d)
    generalize P.coeff d = y at this
    obtain ⟨_, a, q, rfl⟩ := y
    exact Ideal.mul_mem_right _ _ (mem_chart_of_algebra_map ((congrArg V.valuation ((T.ev x).commutes a)).symm.trans_lt this) _ rfl)
  obtain ⟨w, o⟩ := exists_valuation_over_prime_2 (RingHom.ker χ)
  exact ⟨w, fun a => (o ⟨_, m.top_bound_le_subgroup_bound le a.2⟩).imp_right (·.trans (by rw [← q, RingHom.mem_ker, RingHom.mem_ker, mul_106])),
    fun b t => (o ⟨b, t⟩).2.trans (com_109 _)⟩
theorem split_frame_of_compatible_lifts (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (hp : p.Prime) (l : m.Ari_100 A) (r : m.cartier_image_condition Alg_100 x) (compatible_lift_of_unit_eval : ∀ f ∈ m.B V A, CompatibleRingLift V (τ f)) : m.SplitInvariantFrame V A := by
  obtain ⟨w, g1, g2⟩ := valuation_lt_one_iff_coeff_bounds h c u ty hp l.le compatible_lift_of_unit_eval
  obtain ⟨v, wed_100⟩ := valuation_lt_one_iff_weighted_bounds V τ
  have quadratic_residual_le_two := fun b (t : b ∈ m.B V A) j => wed_100 _ (compatible_lift_of_unit_eval _ (coeff_recursive_weight_mem t j))
  replace g2 : ∀ b ∈ m.B V A, w.valuation (T.ι b) < 1 ↔ ∀ j, v.valuation (T.ι ((T.recursive_weight_bound b).coeff j)) < 1 := fun b t =>
    (g2 b t).trans (forall_congr' fun j => (quadratic_residual_le_two b t j).2.symm)
  have scaled_det_eq_of_mem_span : ∀ {a b}, v.valuation a < 1 → b ∈ v → v.valuation (a * b) < 1 := fun i j => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left zero_le i ((v.valuation_le_one_iff _).2 j))
  suffices key : ∀ g ∈ m.Γ, (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A by
    refine h.split_invariant_frame_of_valuation hp l fun g a w' u' i => ?_
    letI := hypersurface_bound_of_jacobian V l.le
    obtain ⟨G, _, _, _, _, _, _, κ, exists_injective_matrix_extension, -, -, cont_diff_at_smul_fderiv_apply⟩ := l.exists_independent_descent fun _ => h.exi_104
    obtain ⟨q, _, e⟩ := g1.exists_common_valuation_denominator A
    obtain ⟨q', _, e'⟩ := u'.exists_common_valuation_denominator A
    obtain ⟨t, k⟩ := exists_prime_le_of_derivative_det_not_mem (G := G) (A := m.A V ⊤) q' q fun a z =>
      (ideal_extension_property l.le).2 ((e _).2 ((g1 a).2.2 ((u' a).2.1 ((e' _).1 ((ideal_extension_property l.le).1 z)))))
    obtain ⟨t, rfl⟩ := exists_injective_matrix_extension t
    have := key (t * g * t.1⁻¹) (mul_mem (mul_mem t.2 a) (inv_mem t.2)) fun b o => by
      have o' := l.trace_span_of_paired_scalars V (inv_mem t.2) o
      have := (e _).1 (k ⟨_, sub_mem (l.trace_span_of_paired_scalars V a o') o'⟩ ((e' _).2 (i _ o')))
      rw [cont_diff_at_smul_fderiv_apply] at this
      replace this : w.valuation (T.ι (T.ρ t (T.ρ g (T.ρ t.1⁻¹ b) - T.ρ t.1⁻¹ b))) < 1 := this
      rwa [map_sub (T.ρ t), action_inv_apply, ← rho_mul_apply, ← rho_mul_apply] at this
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using l.isi_100.conj_mem' ⟨_, l.le this⟩ this t
  intro g a i
  replace i : ∀ b ∈ m.B V A, v.valuation (T.ι (T.ρ g b - b)) < 1 := fun b t => by
    rw [eq_sum_polynomial_coefficients (T.ρ g b - b), map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => (g2 _ (sub_mem (l.trace_span_of_paired_scalars V a t) t)).1 (i b t) j
  have hom : ∀ j, ∀ b ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ideal_tuple_condition j b → T.ι b ∈ v → T.ι (T.ρ g b) ∈ v → v.valuation (T.ι (T.ρ g b - b)) < 1 := fun j b t d o o' => by
    have exists_approximation_of_norm_lt : T.ι b / T.ι 1 ∈ w := by
      rw [map_one, div_one]
      by_contra n
      obtain ⟨s, s1, y, mixed_anticommutator_eq_scaled_delta, e, q⟩ := h.exists_column_choice_for_det_product l.le g1 (ThetaLevelHypotheses A).one_mem t (fun z => n (by simp [z])) (by
        simpa using (w.mem_or_inv_mem _).resolve_left n)
      obtain rfl : s = y * b := (mul_one s).symm.trans q
      have y2 := (g2 y mixed_anticommutator_eq_scaled_delta).1 (not_not.1 fun z => n (by
        rw [map_mul, map_mul, (is_unit_at_iff_valuation_eq_one w (g1.int (m.sum_smul_div_pow_mem.1 mixed_anticommutator_eq_scaled_delta).2)).2 z, one_mul] at e
        exact (w.valuation_le_one_iff _).1 e.le))
      refine ((g2 _ s1).2 fun n => ?_).ne e
      rw [map_mul, weight_eq_monomial d, Polynomial.coeff_mul, map_sum]
      refine Valuation.map_sum_lt _ one_ne_zero fun z _ => ?_
      rw [map_mul, Polynomial.coeff_monomial]
      exact scaled_det_eq_of_mem_span (y2 _) (by split_ifs; exacts [o, by simp])
    obtain ⟨s, s1, y, mixed_anticommutator_eq_scaled_delta, e, q⟩ := h.exists_column_choice_for_det_product l.le g1 t (ThetaLevelHypotheses A).one_mem one_ne_zero exists_approximation_of_norm_lt
    obtain ⟨n, z⟩ := not_forall.1 (mt (g2 s s1).2 e.not_lt)
    have q' := congrArg (fun y => (T.recursive_weight_bound y).coeff (n + j)) q
    simp only [mul_one, map_mul, weight_eq_monomial d, Polynomial.coeff_mul_monomial] at q'
    have := Valuation.map_sub_lt _ (i _ (coeff_recursive_weight_mem mixed_anticommutator_eq_scaled_delta (n + j))) (scaled_det_eq_of_mem_span (i _ (coeff_recursive_weight_mem s1 n)) o')
    rwa [← q', ← map_mul, ← map_sub, map_mul (T.ρ g), show ∀ a a' b b' : T.R, a' * b' - a * b - (a' - a) * b' = a * (b' - b) from
      fun _ _ _ _ => by ring, map_mul, map_mul, (is_unit_at_iff_valuation_eq_one v (quadratic_residual_le_two s s1 n).1).2 z, one_mul] at this
  have z0 : (⟨_, r (I 0)⟩ : Alg_100) ≠ 0 := fun z => by simpa [show T.ev x _ = 0 from congrArg Subtype.val z] using valuation_eval_initial_eq_one h c u
  have valuation_subring_coordinate_criterion := fun i t (k : t ∈ A) => m.mem_subgroup_space_of_mem_top i t (l.le k)
  have eq := exists_etale_factorization_1 weighted_projectors_mul_inverse hp h.derivation_of_leibniz_1.1 (τ.comp (ThetaLevelHypotheses A).val) ((τ.comp (T.ρ g).toAlgHom).comp (ThetaLevelHypotheses A).val) (fun b =>
    ⟨⟨_, valuation_subring_coordinate_criterion (I b.succ)⟩ - algebraMap Alg_100 _ ⟨_, r (I b.succ)⟩, by
      simp only [map_sub, AlgHom.commutes]
      exact ⟨sub_eq_of_eq_add' (ty.2.2 b), sub_eq_of_eq_add' ((congrArg τ (m.mem_subgroup_space_of_mem_top _ g a)).trans (ty.2.2 b))⟩⟩)
    (fun b => ⟨algebraic_coordinate_image h c u ty r _, algebraic_coordinate_image h c u ty r _⟩) fun ⟨b, t⟩ o o' => by
      replace o : CompatibleRingLift V (τ b) := o
      replace o' : CompatibleRingLift V (τ (T.ρ g b)) := o'
      let z := (⟨_, r (I 0)⟩ : Alg_100)⁻¹ • m.z (I 0)
      let b' := ∑ j ∈ Finset.range ((T.recursive_weight_bound b).natDegree + 1), (T.recursive_weight_bound b).coeff j * z ^ ((T.recursive_weight_bound b).natDegree - j)
      have e : ∀ t ∈ m.Γ, τ (T.ρ t b') = τ (T.ρ t b) := fun t k => by
        have : τ (T.ρ t z) = 1 := by
          rw [map_smul, map_smul, m.mem_subgroup_space_of_mem_top _ t k, inv_smul_eq_iff₀ z0, ty.2.1, Algebra.smul_def, mul_one]; rfl
        conv_rhs => rw [eq_sum_polynomial_coefficients b]
        simp only [b', map_sum, map_mul, map_pow, this, one_pow, mul_one]
      have e1 : τ b' = τ b := by simpa using e 1 (one_mem _)
      rw [← e1] at o
      rw [← e g a] at o'
      change WeightedIrreducibilityBounds V (τ (T.ρ g b) - τ b)
      rw [← e1, ← e g a, ← map_sub]
      refine (wed_100 _ fun d => by rw [map_sub, map_sub]; exact sub_mem (o' d) (o d)).2.1 (hom (T.recursive_weight_bound b).natDegree b' ((ThetaLevelHypotheses A).sum_mem fun j _ =>
        mul_mem (recursive_coeff_mem_2 t j) (pow_mem ((ThetaLevelHypotheses A).smul_mem (valuation_subring_coordinate_criterion _) _) _)) (fun s y => ?_) (wed_100 _ o).1 (wed_100 _ o').1)
      simp only [b', map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j q => ?_
      have := total_degree_mul_le_of_add_le (recursive_coeff_mem_1 b j) (total_degree_pow_le_of_mul_le (f := z) (j := 1) (fun s y => by simp [z, eval_chart_coordinate]) ((T.recursive_weight_bound b).natDegree - j)) s y
      rwa [one_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 q))] at this
  refine A.inv_mem_iff.1 (m.mem_of_fixed_evaluations (x := x) l.op l.le (inv_mem a) fun f t => ?_)
  obtain ⟨n, q⟩ := h.exists_pow_mul_mem hp t
  have : τ (T.ρ g (p ^ n * f)) = τ (p ^ n * f) := eq ⟨_, (m.sum_smul_div_pow_mem.1 q).1⟩ (compatible_lift_of_unit_eval _ q) (compatible_lift_of_unit_eval _ (l.trace_span_of_paired_scalars V a q))
  have := (ty.1 _).symm.trans ((congrArg constantCoeff this).trans (ty.1 _))
  rw [eval_action] at this
  simpa [hp.ne_zero] using this
omit h c u ty
theorem integral_factor_of_commuting_transform (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) : valuation_field_compatibility_1 := fun _ _ _ _ _ _ _ hp _ h _ o le n k => k.elim (h.inertia_action_of_finite_order hp ⟨o, le, n⟩)
  fun ⟨_, _, _, c, r, u, ty, compatible_lift_of_unit_eval⟩ => split_frame_of_compatible_lifts h c u ty weighted_projectors_mul_inverse hp ⟨o, le, n⟩ r compatible_lift_of_unit_eval

end finite_scale_index.admissible_weight
