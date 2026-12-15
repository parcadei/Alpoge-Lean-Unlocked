import P.ExistsRingRealizationOfStabilizer_M00447
import P.ScaledBallMeanLeIntegral_M94096

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.AnalyticCoordinates_3
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound Subring LocalEvaluationField exists_large_orbit_image_subset
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {p : ℕ} [hp : Fact p.Prime] {v : PadicComplexValuation p} {𝓗 : Set (transform_compatible D.n ℚ)}
  {l N e M M' : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {R R' U B Z : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing B] [CommRing Z]
  {δ : W.ModularDivisibilityData v M R} {a : AnalyticLocalSection v C s M} {ι₀ : R →+* a.R} {δ' : W.ModularDivisibilityData v M' R'} {x : a.R →+* v.V} {y : complex_coordinate_condition D.n ℝ}
  {E : Matrix (Fin s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R}

theorem det_rename_update_eq_update_row {k : Type} [Field k] [CharZero k] : IsUnit (p : k) := (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit
theorem pow_dvd_of_integral_evaluations (h : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.power_series_evaluation_condition x y E ∧ IsUnit (x r)) (k : ℕ) (r)
    (u : ∀ x y E, a.power_series_evaluation_condition x y E → (x r : ℂ) / p ^ k ∈ v.V) : (p : a.R) ^ k ∣ r := by
  have p0 : (p : ℂ) ≠ 0 := det_rename_update_eq_update_row.ne_zero
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ : (p : a.R) ∣ r := by_contra fun n => by
      obtain ⟨x, y, E, o, i⟩ := h r n
      rw [show x r = p * (p ^ k * ⟨_, u x y E o⟩) from Subtype.ext (by simp; field_simp; ring)] at i
      exact v.lt.ne ((v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left i))
    exact pow_succ' (p : a.R) k ▸ mul_dvd_mul_left _ (ih r fun x y E o => by convert u x y E o using 1; simp; field_simp; ring)
omit hp in
theorem integer_embedding_mem_valuation_ring (b : 𝓞 K) : ((b : K) : ℂ) ∈ v.V :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((b.isIntegral_coe.map K.val.toRingHom.toIntAlgHom).tower_top (A := v.V))
  (show w.1 = (b : K) from e) ▸ w.2
theorem lift_of_base_change (hs : BaseChangeCompatibility a δ ι₀) (o : a.power_series_evaluation_condition x y E) : W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v (x.comp ι₀)).comp δ.φ) := ((hs.on x y E).1 o).1.exists_residue_specialization δ.mul_mem_both.le
variable (A : W.LocalArithmeticCompatibility H N)
theorem eval_integer_component (hs : BaseChangeCompatibility a δ ι₀) (o : a.power_series_evaluation_condition x y E) (b : 𝓞 K) : (x (ι₀ (δ.φ (integer_component_hom A _ b))) : ℂ) = (b : K) :=
  (lift_of_base_change hs o _).lift_unique_of_jacobian (A.eventually_scale_pow_mul_le (lift_of_base_change hs o).pow_mul_mem_of_span_mul_le b)
theorem mul_selected_image_eq_one (hf : ∀ l, f l * ι₀ (δ.φ (complexity_functional_splitting A _ i)) = ι₀ (δ.φ (complexity_functional_splitting A _ l))) : f (W.i δ.j) * ι₀ (δ.φ (complexity_functional_splitting A _ i)) = 1 := by
  rw [hf, splitting_apply_index, map_one, map_one]
theorem field_condition_of_base_element {b : AnalyticLocalSection v C s 3} {ι : R →+* b.R} {f : Fin (C.r 3) → b.R} (hf : ∀ l, f l * ι (δ.φ (complexity_functional_splitting A _ i)) = ι (δ.φ (complexity_functional_splitting A _ l))) (r : R) :
    ring_coordinate_condition b f (ι r) := fun F _ _ z => by
  set L := Subring.closure (z '' (Set.range f ∪ {c | ∀ i, b.d i c = 0}))
  let k : Subfield F := { (Subalgebra.algebraicClosure L F).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv h }
  have exists_uniform_adjoint_residual_bound : ∀ a c, a * c = 1 → z c ∈ k → z a ∈ k := fun a c u w =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, u, map_one] : z a * z c = 1) ▸ inv_mem w
  have coordinate_bound_of_growth : ∀ l, z (f l) ∈ k := fun l => isAlgebraic_algebraMap (⟨_, subset_closure ⟨_, .inl ⟨l, rfl⟩, rfl⟩⟩ : L)
  have m := mem_of_components_and_splitting A (T := k.toSubring.comap ((z.comp ι).comp δ.φ)) (fun a c u => exists_uniform_adjoint_residual_bound _ _ (by rw [← map_mul, ← map_mul, u, map_one, map_one]))
    (fun a => (a.isIntegral.map_of_comp_eq (Int.castRingHom L) (((z.comp ι).comp δ.φ).comp (integer_component_hom A _)) (RingHom.ext_int _ _)).isAlgebraic)
    fun l => show z _ ∈ k from hf l ▸ map_mul z _ _ ▸ mul_mem (coordinate_bound_of_growth l) (exists_uniform_adjoint_residual_bound _ _ (by rw [mul_comm, hf, splitting_apply_index, map_one, map_one]) (coordinate_bound_of_growth _))
  have : Algebra.IsAlgebraic L (Subalgebra.algebraicClosure L F) := ⟨fun x => (isAlgebraic_algHom_iff (Subalgebra.val _) Subtype.val_injective).1 x.2⟩
  exact IsIntegral.trans_isAlgebraic L (S := Subalgebra.algebraicClosure L F) (integral_over_subfield_of_etale δ.transfer_invariant_valuation_predicate.1 (z.comp ι) k
    (fun _ => eval₂_mem (s := k.toSubring.comap (z.comp ι)) (fun _ _ => intCast_mem _ _) fun _ => m _) r)
variable (V : W.GoodReductionPrime N v) (sat : paired_representation_bounds_empty) (hs : BaseChangeCompatibility a δ ι₀)
include V sat hs
theorem is_unit_of_valuation_one {b : 𝓞 K} (h : v.V.valuation (b : K) = 1) : IsUnit (ι₀ (δ.φ (integer_component_hom A _ b))) := by
  have := a.tendsto_of_completion_fixed
  have n : ((b : K) : ℂ) ≠ 0 := fun e => by simp [e] at h
  obtain ⟨z, u⟩ := V.pr.2.2.2 _ (inv_mem (b : K).2) ((v.V.valuation_le_one_iff _).1 (by simp [h]))
  refine isUnit_of_mul_isUnit_left (y := z) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot
    (Ideal.span {(p : a.R)}) (Ideal.mem_span_singleton.2 (pow_one (p : a.R) ▸ pow_dvd_of_integral_evaluations (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 1 _
      fun x y E o => ?_))))
  convert neg_mem (mul_mem (integer_embedding_mem_valuation_ring b) u) using 1
  simp [-RingHom.coe_comp, eval_integer_component A hs o]; field_simp; ring
theorem prime_power_dvd_component_sub {b : 𝓞 K} {z : ℤ} {k : ℕ} (u : (((b : K) : ℂ) - z) / p ^ k ∈ v.V) (ξ : a.R →+* Z) :
    (p : Z) ^ k ∣ ξ (ι₀ (δ.φ (integer_component_hom A _ b))) - z := by
  simpa using map_dvd ξ (pow_dvd_of_integral_evaluations (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 k (ι₀ (δ.φ (integer_component_hom A _ b)) - z) fun x y E o => by
    simpa [-RingHom.coe_comp, eval_integer_component A hs o] using u)
omit V sat hs

variable [Algebra B U] [IsLocalization.Away (p : B) U] {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S δ.j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v)) →+* Q} {G : Fin (C.r 3) → Q}
  {ι : a.R →+* B} {η : Q →+* U} {g : Fin (C.r 3) → B} {w : U}
omit hp in
variable (U) in
theorem affine_lie_morphism_of_torsion_fixed (x : B →+* Z) (u : IsUnit (p : Z)) : ∃ z : U →+* Z, ∀ b, z (algebraMap B U b) = x b :=
  ⟨_, IsLocalization.Away.lift_eq (p : B) (map_natCast x p ▸ u)⟩
variable (ι η) in
def power_series_evaluation_condition (x : B →+* v.V) (y : complex_coordinate_condition D.n ℝ) (β : transform_compatible D.n ℚ) : Prop := (∃ E, a.power_series_evaluation_condition (x.comp ι) y E) ∧ ∃ (h : β ∈ 𝓗) (z : U →+* ℂ),
  (∀ b, z (algebraMap B U b) = x b) ∧ ∀ q : Q, W.IntegralMatrixHypotheses y (q.1 ⟨β, h⟩) (z (η q))
variable (T : ConstantSectionPresentation Q μ G) (sq : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))))
  (hg : ∀ l, algebraMap B U (g l) = w * η (G l))
include T sq hg
theorem projective_box_chart_specialization {Y o m e₀} (transcendence_basis_specialization_step : W.ProjectiveBoxChart (T := Y) o m e₀) (hf : ∀ l, f l * ι₀ (δ.φ (complexity_functional_splitting A _ i)) = ι₀ (δ.φ (complexity_functional_splitting A _ l))) :
    projective_coordinate_compatibility a ι (power_series_evaluation_condition ι η) g o m e₀ f := by
  rintro x y β I τ ϑ ⟨-, b, z, hz, ev⟩ matrix_reduction_of_auxiliary_bounds cc h j l
  obtain ⟨τ', t1, t2⟩ := transcendence_basis_specialization_step y τ matrix_reduction_of_auxiliary_bounds.2.2.1
  have := NoZeroDivisors.to_isDomain (IntegralValuations.ZeroFreePolydisc Y ℂ)
  obtain ⟨z0, matrix_submodule_bound_combined⟩ := t2 _ (A.theta_coordinate_ne_zero (j := δ.j) (ev 1).1 fun r u => (T.mu (inclusion le_sup_left ⟨r, u⟩) _ ▸ ev _ :).pow_mul_mem_of_span_mul_le)
  obtain ⟨θ, k⟩ := affine_lie_morphism_of_torsion_fixed U ϑ (map_natCast (algebraMap ℂ (IntegralValuations.ZeroFreePolydisc Y ℂ)) p ▸ det_rename_update_eq_update_row.map _)
  let χ : Q →+* W.L (o.pr y) := ((Pi.evalRingHom _ (⟨_, b⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (ev q).pow_mul_mem_of_span_mul_le
  have c : ∀ q, MvPowerSeries.constantCoeff (θ.comp η q) = MvPowerSeries.constantCoeff (τ'.comp χ q) := fun q =>
    (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : B)) (j := MvPowerSeries.constantCoeff.comp θ) (k := z)
      (RingHom.ext fun r => ((congrArg _ (k r)).trans (cc r)).trans (hz r).symm)) _).trans ((t1 _).trans (ev q).2.2).symm
  have al : ∀ r O, r.1 ∈ algebraic_relation_of_cofinite_specializations W.F O → (θ.comp η).comp μ r = (τ'.comp χ).comp μ r := fun r O u => algebraic_image_eq_of_residue_eq (ε := MvPowerSeries.constantCoeff)
    (fun _ => rfl) (is_algebraic_of_specializations u) (c _)
  have key := RingHom.congr_fun (dist_le_of_observable_family_close.T.ring_hom_ext_of_congruent T.exists_unique_adic_variable_lift.1 _ (RingHom.ker_ne_top MvPowerSeries.constantCoeff) (θ.comp η) (τ'.comp χ)
    (hom_ext_sup (ext_of_eq_on_splitting A (fun r => al _ _ (A.integer_image_mem_valuation_ring ⊤ r)) fun l => mul_right_cancel₀ (b := τ (m.z (e₀ (W.i δ.j))))
      (fun e => z0 ((matrix_reduction_of_auxiliary_bounds.2.2.1 _).symm.trans (e ▸ map_zero _))) ?_) (RingHom.ext fun r => al _ _ r.2))
    fun q => (RingHom.sub_mem_ker_iff _).2 (c q))
  · rw [← k, ← k, hg, hg, map_mul, map_mul, ← matrix_submodule_bound_combined β l (χ (G l)) (T.g l _), ← matrix_submodule_bound_combined β j (χ (G j)) (T.g j _), show θ (η (G j)) = τ' _ from key _,
      show θ (η (G l)) = τ' _ from key _]
    ring
  refine Eq.trans ?_ (matrix_submodule_bound_combined 1 l _ ((T.mu _ _).trans (by rw [map_one]; rfl))).symm
  rw [show ((θ.comp η).comp μ).comp _ _ = _ from (congrArg θ (sq _)).trans (k _), ← hf, map_mul, map_mul, mul_right_comm, h, mul_right_comm,
    ← map_mul, ← map_mul, mul_selected_image_eq_one A hf]
  simp
variable (t : Stab v C e 𝓗) (mem_weight_of_fixed_of_mem_weight : IsUnit w)
include V sat hs t mem_weight_of_fixed_of_mem_weight
include A in
theorem exists_common_minimal_divisor (polynomial_expression_le_exp_bound : exists_chart_with_integral_ratios) (k : Type) [Field k] [CharZero k] (O : ValuationSubring k) (x : B →+* O) :
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x (g l) ≠ 0 ∧ ∀ l', x (g l) ∣ x (g l') := by
  obtain ⟨z, hz⟩ := affine_lie_morphism_of_torsion_fixed (p := p) U (O.subtype.comp x) det_rename_update_eq_update_row
  obtain ⟨β, b⟩ := T.pr _ (RingHom.ker_isPrime (z.comp η))
  let pr := ((Pi.evalRingHom _ β).comp Q.subtype).rangeRestrict
  obtain ⟨ζ, k⟩ : ∃ ζ : _ →+* k, ∀ q, ζ (pr q) = z (η q) := ⟨pr.liftOfSurjective (RingHom.rangeRestrict_surjective _)
    ⟨z.comp η, fun q u => b q (congrArg Subtype.val u)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have r : ∀ c (r : W.S δ.j), c.1 = r.1 → ζ c = x (ι (ι₀ (δ.φ r))) := fun c r u => (congrArg ζ (show c = pr (μ (inclusion le_sup_left r)) from
    Subtype.ext (u.trans (T.mu (inclusion le_sup_left r) β).symm))).trans ((k _).trans ((congrArg z (sq r)).trans (hz _)))
  obtain ⟨S, m, h⟩ := polynomial_expression_le_exp_bound _ _ _ _ W _ H N A p v V δ.j _ β _ (pr ∘ G) _ (t _ β.2).1 (fun c u => ⟨_, T.mu (inclusion le_sup_left ⟨c, u⟩) β⟩)
    (fun l => (T.g l β).trans (div_eq_inv_mul _ _)) _ O ζ (fun c u => r c ⟨_, u⟩ rfl ▸ Subtype.prop _)
    (fun c b u n => r c (integer_component_hom A _ b) u ▸ (O.valuation_eq_one_iff _).1 (((is_unit_of_valuation_one A V sat hs n).map ι).map x)) (by_contra fun n =>
      RingHom.ker_ne_top (ζ.comp pr) (top_le_iff.1 (T.sp.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => by_contra fun u => n ⟨l, u⟩)))))
  have e : ∀ l, (x (g l) : _) = z w * ζ ((pr ∘ G) l) := fun l => (hz _).symm.trans (by rw [hg, map_mul, ← k]; rfl)
  refine ⟨S, m, fun l u => ⟨fun n => mul_ne_zero (mem_weight_of_fixed_of_mem_weight.map z).ne_zero (h l u).1 ((e l).symm.trans (congrArg _ n)),
    fun l' => ⟨⟨_, (h l u).2 l'⟩, Subtype.ext ((e l').trans (Eq.trans ?_ (congrArg (· * _) (e l).symm)))⟩⟩⟩
  rw [mul_assoc, mul_div_cancel₀ _ (h l u).1]
theorem level_action_intertwines (integral_ring_principle : valuation_derivative_bound_1) {δ' : W.ModularDivisibilityData v 3 R'} {b : AnalyticLocalSection v C s 3} {ι₁ : R' →+* b.R} (hb : BaseChangeCompatibility b δ' ι₁) {f : Fin (C.r 3) → b.R}
    (hf : ∀ l, f l * ι₁ (δ'.φ (complexity_functional_splitting A _ i)) = ι₁ (δ'.φ (complexity_functional_splitting A _ l))) : coordinate_field_relation a b ι (power_series_evaluation_condition ι η) g i f := by
  obtain ⟨Y, _, lam, φ', d, c, h⟩ := exists_ring_realization_of_stabilizer (j' := δ'.j) A t T
  obtain ⟨Z, _, i₁, i₂, -, top, -, -, un, -⟩ := integral_ring_principle ℤ U R' (Int.castRingHom U) (Int.castRingHom R')
  obtain ⟨m, hm⟩ := h.ext Z (i₁.comp η) (i₂.comp δ'.φ)
  obtain ⟨n, u, o, eq⟩ := sum_bilinear_columns_mul_transpose top (δ'.g.map i₂ * m * δ.g⁻¹.map (((i₁.comp (algebraMap B U)).comp ι).comp ι₀))
  obtain ⟨⟨_, k, rfl⟩, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) u
  choose u' hu using hu
  replace hu : ∀ i, algebraMap B U (u' i) = p ^ k * u i := fun i => (hu i).trans (by simp [Algebra.smul_def])
  have core : ∀ (S : Type) [CommRing S] (x : B →+* S) (z : U →+* S) (ψ : R' →+* S), (∀ b, z (algebraMap B U b) = x b) →
      (∀ l, z (η (G l)) = z (η (G (W.i δ'.j))) * ψ (δ'.φ (complexity_functional_splitting A _ l))) → (∀ c, x (ι (ι₀ (δ.φ (integer_component_hom A _ c)))) = ψ (δ'.φ (integer_component_hom A _ c))) →
      ∃ β : Y →+* S, β.comp lam = z.comp η ∧ β.comp φ' = ψ.comp δ'.φ ∧ ∑ i, x (u' i) • (o i).map ψ =
        (p : S) ^ k • (δ'.g.map ψ * c.map β * (δ.g.map ((x.comp ι).comp ι₀))⁻¹) := fun S _ x z ψ hz h1 h2 => by
    obtain ⟨Λ, rfl, rfl⟩ := un S z ψ (RingHom.ext_int _ _)
    obtain rfl : (Λ.comp i₁).comp (algebraMap B U) = x := RingHom.ext hz
    obtain ⟨β, evr_100, blm_100, def_100⟩ := hm _ Λ h1 fun c => (congrArg (Λ.comp i₁) (sq _)).trans (h2 c)
    refine ⟨β, evr_100, blm_100, ?_⟩
    have := congrArg (·.map Λ) eq
    simp only [Matrix.map_mul] at this
    rw [def_100, ← map_weighted_eval_sum_iff _ δ.iso.1.1]
    exact Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply, hu, Finset.mul_sum, mul_assoc]) (congrArg _ this.symm)
  refine ⟨k, n, u', fun i => (o i).map ι₁, ⟨fun _ _ _ => field_condition_of_base_element A hf _, fun j => (hb.t j).1 ▸ field_condition_of_base_element A hf _⟩, ?_, ?_⟩
  · rintro x ψ y β E E' ⟨-, hβ, z, hz, ev⟩ on finset_condition_4
    have p1 := lift_of_base_change hs on
    have p2 := lift_of_base_change hb finset_condition_4
    obtain ⟨c₀, c1, c2⟩ := (A.hk _ _ _ _ (t _ hβ).1).2 y p1.pow_mul_mem_of_span_mul_le p1.le p2.le
    obtain ⟨γ, evr_100, -, def_100⟩ := core ℂ (valuation_nat_eq_one_of_comap_eq v x) z (valuation_nat_eq_one_of_comap_eq v (ψ.comp ι₁)) hz (fun l => (ev _).lift_unique_of_jacobian (complementary_factors_mul_eq_eval (j' := δ'.j) A t T ⟨β, hβ⟩ l ▸
      (ev _).mul ((A.pull _ _ (t _ hβ).1 y p1.pow_mul_mem_of_span_mul_le _ _).2 (p2 _)))) fun c => (eval_integer_component A hs on c).trans (eval_integer_component A hb finset_condition_4 c).symm
    obtain rfl : c.map γ = c₀ := Matrix.ext fun a b => h.ev y ⟨β, hβ⟩ γ a b _ (fun q => (RingHom.congr_fun evr_100 q : γ _ = z _) ▸ ev q) (c1 a b)
    rw [show Matrix.map _ (fun z : v.V => (z : ℂ)) = _ from Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply]) def_100,
      ((hs.on _ _ _).1 on).2, ((hb.on _ _ _).1 finset_condition_4).2, Matrix.mul_assoc, c2, Matrix.smul_mul, Matrix.mul_assoc (_ * _), Matrix.mul_assoc]
    congr 3
    exact (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (integral_extension_map_1 δ.iso.1 (valuation_nat_eq_one_of_comap_eq v ((x.comp ι).comp ι₀))).1)).symm
  rintro S _ x ψ weierstrass_invariants_and_torsion_mem hh hx _ rfl
  let F := algebraMap S (Localization.Away (p : S))
  obtain ⟨z, hz⟩ := affine_lie_morphism_of_torsion_fixed U (F.comp x) (map_natCast F p ▸ IsLocalization.Away.algebraMap_isUnit _)
  have g1 : ∀ l, z (η (G l)) = z (η (G i)) * F.comp ψ (f l) := fun l => (mem_weight_of_fixed_of_mem_weight.map z).mul_left_cancel (by
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hg, ← hg, hz, hz]; exact (congrArg F (hx l)).trans (map_mul F _ _))
  obtain ⟨γ, evr_100, blm_100, def_100⟩ := core _ _ z ((F.comp ψ).comp ι₁) hz (fun l => by
      rw [g1 l, g1 (W.i _), RingHom.comp_apply _ ι₁, ← hf, mul_assoc, ← map_mul, mul_left_comm, mul_selected_image_eq_one A hf, mul_one])
    fun c => congrArg F (sub_eq_zero.1 (eq_zero_of_forall_pow_dvd hh fun k => let ⟨z, u⟩ := exists_integral_derivation_extension hp.out.ne_zero V.pr.2.2.2 (c : K).2 (integer_embedding_mem_valuation_ring c) k
      sub_sub_sub_cancel_right _ _ (z : S) ▸ dvd_sub (prime_power_dvd_component_sub A V sat hs u (x.comp ι)) (prime_power_dvd_component_sub A V sat hb u ψ)))
  have exi_122 : γ.comp (lam.comp (μ.comp (inclusion le_sup_left))) = (((F.comp x).comp ι).comp ι₀).comp δ.φ := RingHom.ext fun r =>
    (RingHom.congr_fun evr_100 _).trans ((congrArg z (sq r)).trans (hz _))
  obtain ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := valuation_matrix_subring.P.analytic_differential_condition_holds_8 s _ _ _ _ _ _ _ _ d c γ _ _ (period_isogeny_map_1 (A.exists_unique_adic_variable_lift _).2.2.1 (γ.comp φ')) h.mor (exi_122 ▸ integral_extension_map_1 δ.iso.1 _)
    (blm_100 ▸ integral_extension_map_1 δ'.iso.1 _)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := adjoin_generator_comparison (f := F) (c := ∑ i, x (u' i) • ((o i).map ι₁).map ψ) (k := (p : S) ^ k) (IsLocalization.injective _
    (Submonoid.powers_le.2 weierstrass_invariants_and_torsion_mem.mem_nonZeroDivisors)) (Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply])
      (def_100.trans (by rw [map_pow, map_natCast])))
  refine ⟨shifted_commutator_sandwich_eq_zero m1, mul_106 dot_product_singleton_words, fun d₀ => ?_⟩
  obtain ⟨d', r⟩ := exists_derivation_localization_2 (R := Localization.Away (p : S)) d₀ p
  refine ad_mul_vec_eq_inclusion_mul_ad_mul_projection d₀ d' _ _ r (by simp) ?_
  convert ad_cube_apply_eq_ad_apply d' _ _ (exi_122 ▸ period_growth_of_dual_coordinates δ.transfer_invariant_valuation_predicate.1 hs.t a.dt _ d') (blm_100 ▸ period_growth_of_dual_coordinates δ'.transfer_invariant_valuation_predicate.1 hb.t b.dt _ d') fun q => sub_eq_zero.1
    (h.aev_100 _ _ _ (residue_derivation_difference_compatible d' γ (.id _) _ d) (fun j => ?_) q) using 3
  · congr 1; ext; simp [F, r, Algebra.smul_def]
  · ext; simp [F, r, Algebra.smul_def]
  have := fun i => (h.mor.ext i).1 ((W.P δ.j).t j)
  simp only [RingHom.comp_apply, ((A.exists_unique_adic_variable_lift _).2.1.dt _ _).1] at this
  simp [this, apply_ite]
omit T sq hg V hs t mem_weight_of_fixed_of_mem_weight hp
theorem polynomial_criterion_of_valuation_bounds (residue_matrix_finset_property : eq_one_of_centralizer_action) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (reg : independent_multiples_small_span_bound) (commute_conj_iff : finite_place_condition_6) (integral_ring_principle : valuation_derivative_bound_1) (valuation_differential_condition_holds : etale_and_finite_of_bounded_monic_relations) (pt : ThetaDivisionTower) (tendsto_of_completion_fixed : modular_matrix_condition_9) (valuation_derivative_condition_holds : finite_etale_localization_model_exists) (polynomial_expression_le_exp_bound : exists_chart_with_integral_ratios) : curve_critical_locus_bound := by
  refine fun D C s K W l H N A p hp v V Y o m e₀ transcendence_basis_specialization_step => ⟨W.k, fun M e 𝓗 t a ⟨R, _, δ, ι₀, hs⟩ i f cf => ?_⟩
  obtain ⟨Q, μ, G, T⟩ := exists_uniform_fixed_space_bounds (j := δ.j) A t V residue_matrix_finset_property eventually_analytic_orbit_relation reg commute_conj_iff integral_ring_principle valuation_differential_condition_holds pt
  obtain ⟨-, -, mul_vec_eq_zero_of_det_ne_zero, κ, determinant_product_equations_of_pos, det_102⟩ := sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs
  have hf := (mul_vec_eq_zero_of_det_ne_zero (complexity_functional_splitting A _) fun _ => rfl).2 i f cf
  obtain ⟨U, _, ρ, η, sq, top, u1, mem_subfield_of_algebraic_sequence, un, -⟩ := integral_ring_principle _ _ _ κ μ
  obtain ⟨-, _, exists_uniform_bound_of_bounded_displacement, ⟨ε, eval_product_coeff_relation, -⟩, -⟩ := (tendsto_of_completion_fixed p _ R _ hp.out δ.transfer_invariant_valuation_predicate).2 _ ι₀ hs.cp
  obtain ⟨B, ι, evr_100, blm_100, def_100, par_102, _⟩ := valuation_derivative_condition_holds p a.R U ρ a.aeval_mem_span_of_quotient_span (have := δ.transfer_invariant_valuation_predicate.2.2; (RingEquiv.ofBijective _ exists_uniform_bound_of_bounded_displacement).symm.toMulEquiv.isDomain _)
    (letI := ε.toAlgebra; haveI : Algebra.FiniteType _ _ := etale_finite_type eval_product_coeff_relation; Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin s.m) (ZMod p)) _)
    (u1 T.exists_unique_adic_variable_lift.1) (mem_subfield_of_algebraic_sequence T.exists_unique_adic_variable_lift.2)
  replace evr_100 : ∀ r, algebraMap B U (ι r) = ρ (algebraMap _ _ r) := RingHom.congr_fun evr_100
  have sq' : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))) := fun r =>
    (RingHom.congr_fun sq _).symm.trans ((congrArg ρ (RingHom.congr_fun determinant_product_equations_of_pos r)).trans (evr_100 _).symm)
  obtain ⟨⟨_, k, rfl⟩, hg⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) fun l => ι (f (W.i δ.j)) • η (G l)
  choose g hg using hg
  replace hg : ∀ l, algebraMap B U (g l) = algebraMap B U (p ^ k * ι (f (W.i δ.j))) * η (G l) := fun l =>
    (hg l).trans ((smul_smul _ _ _).trans (Algebra.smul_def _ _))
  have monomial_unit := IsLocalization.Away.algebraMap_isUnit (S := U) (p : B)
  have mem_weight_of_fixed_of_mem_weight : IsUnit (algebraMap B U (p ^ k * ι (f (W.i δ.j)))) := by
    rw [map_mul, map_pow]; exact (monomial_unit.pow k).mul (((IsUnit.of_mul_eq_one _ (mul_selected_image_eq_one A hf)).map ι).map _)
  refine ⟨B, _, ι, power_series_evaluation_condition ι η, k, g, ⟨blm_100, isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_right.2 fun r u =>
    Subtype.ext (monomial_unit.mul_left_eq_zero.1 (congrArg Subtype.val u))), def_100, par_102, fun x y E on β hβ => ?_, fun x y E on => ?_, ?_,
    exists_common_minimal_divisor A V sat hs T sq' hg t mem_weight_of_fixed_of_mem_weight polynomial_expression_le_exp_bound⟩, projective_box_chart_specialization A T sq' hg transcendence_basis_specialization_step hf, fun b ⟨R', _, δ', ι₁, hb⟩ i' f' cf' => level_action_intertwines A V sat hs T sq' hg t mem_weight_of_fixed_of_mem_weight integral_ring_principle hb
      (((sat _ _ _ _ W _ H N A p v V 3 R' δ' b ι₁ hb).2.2.1 (complexity_functional_splitting A _) fun _ => rfl).2 i' f' cf')⟩
  · have p1 := lift_of_base_change hs on
    obtain ⟨z₀, h0⟩ := affine_lie_morphism_of_torsion_fixed (p := p) (Localization.Away (p : a.R)) (valuation_nat_eq_one_of_comap_eq v x) det_rename_update_eq_update_row
    have p2 := det_102 x y E z₀ on (RingHom.ext h0)
    let χ : Q →+* W.L y := ((Pi.evalRingHom _ (⟨_, hβ⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (T.pt y p1.pow_mul_mem_of_span_mul_le p1.le).1 q _
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := un _ z₀ ((W.ev y).comp χ) (RingHom.ext fun r => (p2 r).lift_unique_of_jacobian
      ((congrArg (W.IntegralMatrixHypotheses y · _) (T.mu r ⟨_, hβ⟩)).mp (eval_eq_residue_of_close p1.pow_mul_mem_of_span_mul_le (χ (μ r)))))
    have unit_equation_ratio_height_le : ∀ r, z (algebraMap B U (ι r)) = x r := fun r => (congrArg z (evr_100 r)).trans ((RingHom.congr_fun map_zeta_ratio_inv_action _).trans (h0 r))
    have exists_uniform_adjoint_residual_bound : ∀ b, z.comp (algebraMap B U) b ∈ v.V := fun b => by
      letI := ι.toAlgebra
      obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq x (z.comp (algebraMap B U)) (RingHom.ext unit_equation_ratio_height_le).symm
        (blm_100.to_isIntegral b))
      exact e ▸ w.2
    have e : (RingHom.codRestrict _ _ exists_uniform_adjoint_residual_bound).comp ι = x := RingHom.ext fun r => Subtype.ext (unit_equation_ratio_height_le r)
    have ev : ∀ q : Q, W.IntegralMatrixHypotheses y (q.1 ⟨β, hβ⟩) (z (η q)) := fun q => ⟨p1.pow_mul_mem_of_span_mul_le, _, (RingHom.congr_fun determinant_product_equations_of_fintype q).symm⟩
    refine ⟨_, ⟨e, ⟨E, e.symm ▸ on⟩, hβ, z, fun _ => rfl, ev⟩, fun x' ⟨e', _, _, z', h', eval_sum_eq_zero_map⟩ => RingHom.ext fun b => Subtype.ext
      ((h' b).symm.trans (top.ge.trans (sup_le (c := z'.eqLocus z) ?_ ?_) trivial))⟩
    · rintro _ ⟨r, rfl⟩
      exact RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : a.R)) (j := z'.comp ρ) (k := z.comp ρ) (RingHom.ext fun r =>
        ((congrArg z' (evr_100 r)).symm.trans ((h' _).trans (congrArg _ (RingHom.congr_fun e' r)))).trans ((unit_equation_ratio_height_le r).symm.trans (congrArg z (evr_100 r))))) r
    rintro _ ⟨q, rfl⟩
    exact (eval_sum_eq_zero_map q).lift_unique_of_jacobian (ev q)
  · have p1 := lift_of_base_change hs on
    obtain ⟨z, hz⟩ := affine_lie_morphism_of_torsion_fixed (p := p) U (valuation_nat_eq_one_of_comap_eq v x) det_rename_update_eq_update_row
    obtain ⟨β, h⟩ := (T.pt y p1.pow_mul_mem_of_span_mul_le p1.le).2 (z.comp η) (by
      rw [RingHom.comp_assoc, ← sq]; exact det_102 _ y E (z.comp ρ) on (RingHom.ext fun r => (congrArg z (evr_100 r)).symm.trans (hz _)))
    refine ⟨β, β.2, fun β' => ⟨fun ⟨_, b, z', h', ev⟩ => (h ⟨β', b⟩).1 ?_, fun ⟨γ, c, e⟩ =>
      ⟨⟨E, on⟩, e ▸ mul_mem_of_level_three A t β c, z, hz, (h ⟨β', _⟩).2 ⟨γ, c, e⟩⟩⟩⟩
    rwa [IsLocalization.ringHom_ext (.powers (p : B)) (j := z) (k := z') (RingHom.ext fun r => (hz r).trans (h' r).symm)]
  rintro x y β ⟨⟨E, on⟩, hβ, z, hz, ev⟩ l
  have p1 := lift_of_base_change hs on
  have n := A.theta_coordinate_ne_zero p1.pow_mul_mem_of_span_mul_le p1.le
  obtain ⟨eventually_eq_of_equal_invariants, v1⟩ := (A.val _ _ (t _ hβ).1 (W.i δ.j) l).2 y p1.pow_mul_mem_of_span_mul_le
  obtain ⟨⟨-, n', -⟩, v2⟩ := cf _ y E on
  rw [← hz, hg, map_mul, hz, (ev _).lift_unique_of_jacobian (T.g l ⟨β, hβ⟩ ▸ (v1 n).1 :), map_mul, MulMemClass.coe_mul, show (x (ι _) : ℂ) = _ from v2 _]
  simp; field_simp

end finite_scale_index.extended_lie_algebra.AnalyticCoordinates_3
