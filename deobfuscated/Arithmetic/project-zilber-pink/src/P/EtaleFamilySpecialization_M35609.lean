import P.WeightPairingOfTwistedConjugacy_M68252
import P.WeightedIrreducibilityBounds_M56581
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.dedekind_integrality_condition_5
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound Subring LocalEvaluationField Filter Topology IsLocalRing
open valuation_matrix_subring (OrderedFamilyIso BoundedMatrixComparison PeriodGrowthBounds PeriodIsogenyData)
open PolynomialMethods.C (PlaneCurveParametrizationData compatible_residue_maps HasComplexityBound FiniteMatrixPresentation exists_finite_orbit_cover_with_presentations)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {j : Fin W.n} {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N)
include A
theorem etale_family_specialization (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (imp : valuation_differential_condition_2) (pt : ThetaDivisionTower) (conn : valuation_matrix_subring.cocharacter_continuation_condition) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} {g}
    (e : φ.Etale) (i : OrderedFamilyIso (W.P j) W.𝒬 φ g) (q : Ideal R) (k : q.IsPrime) {R₀ n : ℕ} {υ : Fin n → R} {ζ : 𝓞 K} (map_zeta_ratio_inv_action : PlaneCurveParametrizationData R₀ ζ)
    (determinant_product_equations_of_fintype : ∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) {ρ : Option (Fin (C.r 3)) → W.S j}
    (unit_equation_ratio_height_le : ∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) (four_tuple_coordinates : compatible_residue_maps R₀ υ) (h_loc_6351 : ∀ i, HasComplexityBound R₀ υ (φ (ρ i)))
    (h_le_5733 : ∀ b d a, (∀ k, d (φ ((W.P j).t k)) = if b = k then 1 else 0) → PeriodGrowthBounds (W.P j) φ g d a →
      (∀ i, HasComplexityBound R₀ υ (d (υ i))) ∧ ∀ i, HasComplexityBound R₀ υ (a i)) :
    ∃ (a : IntegerRingDomain C s K N) (φ' : _) (g' : _), (W.EtaleFamilyLift a j φ' g' ∧ FiniteMatrixPresentation R₀ a) ∧ ∃ q' : Ideal a.R, q'.IsPrime ∧ q'.comap φ' = q.comap φ := by
  obtain ⟨e0, ok, un, -, e1⟩ := A.exists_unique_adic_variable_lift j
  have specialize_integer_variables := ((etale_reduction_of_etale_coordinates _ _ _ e0).2.2.2.1 R φ).1.2 e
  obtain ⟨⟨d, du⟩, d1⟩ := aev_100 _ _ _ specialize_integer_variables
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := conn s _ R _ φ ok (period_isogeny_map_1 un φ) g i.1
  choose a ha using fun b => (c1 (d b) (((aev_100 _ _ _ e0).2 _ fun i j => (ok.dt i j).1).2 R φ
    ((d b).toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom) fun x y => (congrArg (d b) (map_mul φ x y)).trans
      (((d b).leibniz _ _).trans (congrArg _ (mul_comm _ _))))).exists
  have p1 := (pt D C s K W l H N A j).2.1
  have e2 := RingHom.Etale.stableUnderComposition _ _ (e1 (W.κ.codRestrict _ A.residue_mem_subring) fun _ => rfl) e
  rw [comp_eval₂Hom] at e2
  refine ⟨{
    R := R, dom := inferInstance, o := φ.comp (W.κ.codRestrict _ A.residue_mem_subring), t := φ ∘ (W.P j).t, d := d, dt := du, A := a
    un := map_natCast φ N ▸ (IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.1⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map φ
    exists_unique_adic_variable_lift := e2
    is_algebraic_of_forall_valuation_subrings := fun b b' => congrFun (c2 _ _ _ _ (ha b) (ha b') ((d1 d du).1 b b'))
    translated_coordinate_estimate := curve_point_vanishing_of_fiber_hypotheses d a ha (by rw [show (of fun i k => d i (φ ((W.P j).t k))) = 1 from Matrix.ext du, det_one]; exact isUnit_one)
    i := W.i j, f := fun l => φ ⟨_, A.indexed_value_mem l⟩, eta := weight_pairing_of_twisted_conjugacy A etale_reduction_of_etale_coordinates e rfl
    power_series_evaluation_condition := fun x y E => W.WittCoordinateLift y (x.comp φ) ∧ E = g.map x * W.E j y
    exists_bounded_eliminant_of_invariant_family := (A.exists_set_of_variable_factors j).imp fun T u => ⟨u.1, fun l m => (u.2 l (.inr m)).elim fun P q => (IsUnit.of_mul_eq_one
      (⟨_, eval_mem_of_sup_inf_closed A.residue_mem_subring A.indexed_value_mem P⟩ * ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.2⟩) (Subtype.ext ((mul_assoc _ _ _).symm.trans ((congrArg (· * (W.h (W.i j) j 1)⁻¹)
        (show W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P = W.h (W.i j) j 1 by rw [LocalEvaluationField.h, q, eval₂_mul, eval₂_X] <;> rfl)).trans
        (mul_inv_cancel₀ (A.gen j).2.1))))).map φ⟩
    all := fun x => ⟨fun ⟨y, _, u, _⟩ c => (p1 _).1.1 ⟨y, u⟩ ⟨_, A.residue_mem_subring c⟩ c rfl, fun u =>
      ((p1 (x.comp φ)).1.2 fun b c k => (Subtype.ext k : b = ⟨_, A.residue_mem_subring c⟩) ▸ u c).imp fun _ k => ⟨_, k, rfl⟩⟩
    fr := ?_
    analytic_comp_along_curve := ?_ }, φ, g, ⟨⟨⟨e, i⟩, fun b => ⟨rfl, ha b⟩, fun _ _ _ => Iff.rfl⟩, n, υ, ζ, four_tuple_coordinates, map_zeta_ratio_inv_action,
      (congrArg (fun r => HasComplexityBound R₀ υ (φ r)) (Subtype.ext (unit_equation_ratio_height_le none))).mp (h_loc_6351 none),
      fun l => (congrArg (fun r => HasComplexityBound R₀ υ (φ r)) (Subtype.ext (unit_equation_ratio_height_le (some l)))).mp (h_loc_6351 (some l)),
      fun b => ⟨(determinant_product_equations_of_fintype b).imp fun _ h => congrArg φ (Subtype.ext h), h_le_5733 b _ _ (du b) (ha b)⟩⟩, q, k, rfl⟩
  · rintro x y _ ⟨u, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr j y _ u
    have t := A.theta_coordinate_ne_zero u.pow_mul_mem_of_span_mul_le u.le
    refine ⟨u.pow_mul_mem_of_span_mul_le, (f1 _ (ordered_family_iso_map i x)).1, fun l => (eq_div_iff t).1 ((u ⟨_, A.indexed_value_mem l⟩).lift_unique_of_jacobian (A.integral_matrix_of_theta_ratio u.pow_mul_mem_of_span_mul_le t l)), fun y' E' => ⟨?_, ?_⟩⟩
    · rintro ⟨u', rfl⟩
      obtain ⟨γ, m, rfl⟩ := ((p1 _).2 y y' u).1 u'
      exact ⟨γ, m, rfl, by rw [Matrix.mul_assoc, f2 γ m]⟩
    rintro ⟨γ, m, rfl, k⟩
    refine ⟨((p1 _).2 y _ u).2 ⟨γ, m, rfl⟩, ?_⟩
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) k
    simpa only [← f2 γ m, Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.lift_mul_inv_and_inv_mul γ).1,
      Matrix.mul_one] using this
  rintro x _ _ w ⟨u, rfl⟩ r rfl
  obtain ⟨ξ, rfl, h⟩ := analytic_comp_along_curve A aev_100 imp e specialize_integer_variables du ha u r
  exact ⟨ξ, fun z => g.map (ξ z) * W.E j (w z), rfl, rfl, h.mono fun z h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
omit A

theorem valuation_of_analytic_continuation (local_orbit_comparison : matrix_growth_condition_1) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (imp : valuation_differential_condition_2) (smo_100 : differential_valuation_condition_2) (pt : ThetaDivisionTower) (reg : independent_multiples_small_span_bound) (commute_conj_iff : finite_place_condition_6)
    (conn : valuation_matrix_subring.cocharacter_continuation_condition) : exists_finite_orbit_cover_with_presentations := fun D C s K W l H N A R₀ ⟨_, ζ, map_zeta_ratio_inv_action, z⟩ G => by
  have k : ∀ j (𝔪 : MaximalSpectrum (W.S j)), ∃ (a : IntegerRingDomain C s K N) (φ : _) (g : _), (W.EtaleFamilyLift a j φ g ∧ FiniteMatrixPresentation R₀ a) ∧
      ∃ q : Ideal a.R, q.IsPrime ∧ q.comap φ = 𝔪.asIdeal := fun j 𝔪 => by
    obtain ⟨determinant_product_equations_of_fintype, ρ, unit_equation_ratio_height_le, sl⟩ := z j
    obtain ⟨U, _, _, ι, g, n, υ, q, -, a, b, c, e, four_tuple_coordinates, h_loc_6351, h_le_5733⟩ := sl 𝔪.asIdeal 𝔪.isMaximal
      (by rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 𝔪.isMaximal.ne_top)
    exact e ▸ etale_family_specialization A aev_100 etale_reduction_of_etale_coordinates imp pt conn a b q c map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates h_loc_6351 h_le_5733
  choose a φ g h1 h2 using k
  choose E hE using fun j => (local_orbit_comparison _ _ (fun 𝔪 => (a j 𝔪).R) (φ j) fun 𝔪 => (h1 j 𝔪).1.exists_unique_adic_variable_lift.1).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, h2 j _⟩
  obtain ⟨𝒢, pr, ok⟩ : ∃ 𝒢, (∀ g ∈ 𝒢, FiniteMatrixPresentation R₀ g) ∧ W.integer_domain_family_condition N 𝒢 := ⟨⋃ j, a j '' E j, fun _ m =>
    (Set.mem_iUnion.1 m).elim fun j ⟨𝔪, _, e⟩ => e ▸ (h1 j 𝔪).2, Set.finite_iUnion fun j => (E j).finite_toSet.image _, fun _ m =>
    (Set.mem_iUnion.1 m).imp fun j ⟨𝔪, _, e⟩ => e ▸ ⟨_, _, (h1 j 𝔪).1⟩, fun j k _ _ x => by
      obtain ⟨𝔪, m, y, e⟩ := hE j k x fun _ z => (congrArg x z).trans x.map_zero
      exact ⟨_, Set.mem_iUnion.2 ⟨j, 𝔪, m, rfl⟩, _, _, y, (h1 j 𝔪).1, e⟩⟩
  clear hE E h1 h2 g φ a
  refine ⟨𝒢, ok, ⟨⟨ok.1, A.fin.1, A.fin.2.1⟩, fun y m => ?_, fun p p1 n v y ⟨i, m, t, r, T, hT, u⟩ => ?_,
    fun a ha a' ha' σ d α β x x' y y' E E' F F' u u' c f h m m' transcendence_basis_specialization_step def_101 ist_100 matrix_criterion_of_valuation_reduction parameter_product_le_1 e => ?_,
    fun p p1 n v d al a ha a' ha' α x x' y E E' c h def_101 ist_100 r r' e => ?_⟩, pr⟩
  · obtain ⟨i, t⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
    obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family y m
    obtain ⟨j, k⟩ := exists_ring_model_of_galois_rat_func ⊤ A (top_val_eq (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) m t (fun _ => trivial) hT fun l h =>
      top_val_eq (div_ne_zero (Finset.prod_ne_zero_iff.1 u l h) t)
    have := specialize_of_kernel_inclusion m (show W.S j ≤ W.L y from fun _ u => ((mem_normalized_weight_iff m).1 (k u)).elim fun _ h => h.2.pow_mul_mem_of_span_mul_le)
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j ℂ _
    exact ⟨a, ha, x, _, (b.on _ _ _).2 ⟨e ▸ this, rfl⟩⟩
  · obtain ⟨j, k⟩ := exists_ring_model_of_galois_rat_func v.V A (valuation_nat_cast_eq_one_of_base_mem_1 _ p1 n v.lt) m t r hT u
    obtain ⟨ε, q⟩ := exists_valuation_ring_lift v fun _ u => (mem_normalized_weight_iff m).1 (k u)
    have := is_alg_closed_residue_field_1 v.V
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
    obtain ⟨x, ⟨rfl, -⟩, -⟩ := (smo_100 _ _ φ b.exists_unique_adic_variable_lift.1).1 v.V ε x e
    exact ⟨a, ha, valuation_nat_eq_one_of_comap_eq v x, _, (b.on _ _ _).2 ⟨q, rfl⟩, fun r => (x r).2⟩
  all_goals
    obtain ⟨j, φ, g, b⟩ := ok.2.1 a ha
    obtain ⟨j', φ', g', b'⟩ := ok.2.1 a' ha'
    obtain ⟨tez_100, rfl⟩ := (b.on _ _ _).1 def_101
    obtain ⟨twm_100, rfl⟩ := (b'.on _ _ _).1 ist_100
  · rw [((b.on _ _ _).1 matrix_criterion_of_valuation_reduction).2, ((b'.on _ _ _).1 parameter_product_le_1).2]
    exact (commute_conj_iff D C s K W l H N A j j' σ d α β y y' u u' f h m m' transcendence_basis_specialization_step).2.2.2 _ _ c tez_100.le twm_100.le e
  obtain ⟨c₀, q, q'⟩ := (A.hk j j' d α h).2 y tez_100.pow_mul_mem_of_span_mul_le tez_100.le twm_100.le
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  obtain ⟨g₁, g1⟩ := b.exists_unique_adic_variable_lift.2.1.1.exists_right_inv
  rw [← mul_one c, ← map_one x.mapMatrix, ← g1, map_mul, ← mul_assoc, RingHom.mapMatrix_apply, ← matrix_right_cancel_frame A tez_100.pow_mul_mem_of_span_mul_le tez_100.le e]
  simp only [Matrix.mul_apply]
  have le : W.S j ⊔ W.pS α (W.S j') ⊔ algebraic_relation_of_cofinite_specializations W.F v.V.toSubring ≤ W.NormalizedMultiplicativeWeight y v.V.toSubring :=
    sup_le (sup_le (fun z u => (mem_normalized_weight_iff tez_100.pow_mul_mem_of_span_mul_le).2 ⟨_, r _, tez_100 ⟨z, u⟩⟩) (by
      rintro _ ⟨z, u, rfl⟩
      exact (mem_normalized_weight_iff tez_100.pow_mul_mem_of_span_mul_le).2 ⟨_, r' _, (A.pull d α h y tez_100.pow_mul_mem_of_span_mul_le _ _).2 (twm_100 ⟨z, u⟩)⟩))
      (weighted_sum_bound_1 fun c h => (mem_normalized_weight_iff tez_100.pow_mul_mem_of_span_mul_le).2 ⟨_, h, A.eval_rational_period_map tez_100.pow_mul_mem_of_span_mul_le c⟩)
  exact fun i k => sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (r' _) ((q b a).int (fun _ u => (mem_normalized_weight_iff tez_100.pow_mul_mem_of_span_mul_le).1 (le u))
    ((((reg D C s K W l H N A j j').2.2 d α h).2 _ (G p p1 n v d al)).1 b a).2.2)) (r _)
end finite_scale_index.extended_lie_algebra.dedekind_integrality_condition_5
