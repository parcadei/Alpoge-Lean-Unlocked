import P.ExistsHomogeneousOfBoundedPolynomial_M81382

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField IsLocalRing
open Subring (inclusion)
open valuation_matrix_subring (OrderedFamilyIso PeriodGrowthBounds)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {p : ℕ} [hp : Fact p.Prime] {v : PadicComplexValuation p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ModularDivisibilityData v M R} {δ' : W.ModularDivisibilityData v M' R'} {a : AnalyticLocalSection v C s M} {b : AnalyticLocalSection v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
  (A : W.LocalArithmeticCompatibility H N) (P : W.GoodReductionPrime N v)
include A P

theorem exists_column_choice_for_det_product (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (tendsto_of_completion_fixed : modular_matrix_condition_9) (differentiability_of_modular_condition : smooth_continuity_condition_3) (is_adic_complete_of_cauchy_limits : valuation_height_condition_6) (exists_level_compatible_map : valuation_product_condition_3) (h : BaseChangeCompatibility a δ ι) (r : a.R) (n : ¬ (p : a.R) ∣ r) :
    ∃ a' ∈ W.local_section_set v M, ∃ η, CompatibleTorsionAction a a' r η := by
  obtain ⟨r₀, e⟩ := h.cp.2.2.1 r
  have transfer_invariant_valuation_predicate := graded_generators_localization etale_reduction_of_etale_coordinates δ.transfer_invariant_valuation_predicate (a := r₀) fun u => n (by simpa using e.add (exists_monic_division_degree_bound ι u))
  set h_loc_230 := algebraMap R (Localization.Away r₀) with e₀
  obtain ⟨x, y, t, -⟩ := (differentiability_of_modular_condition _ _ _ _ W _ H _ A p v P M R δ).2.2.2 _ h_loc_230 transfer_invariant_valuation_predicate 1 fun u =>
    ((Ideal.Quotient.isDomain_iff_prime _).1 transfer_invariant_valuation_predicate.2.2).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 u))
  obtain ⟨a', ι', h'⟩ := mk A P tendsto_of_completion_fixed is_adic_complete_of_cauchy_limits (push δ h_loc_230 transfer_invariant_valuation_predicate x t)
  obtain ⟨η, e', -⟩ := lift tendsto_of_completion_fixed h a'.tendsto_of_completion_fixed (ι'.comp h_loc_230)
  have c : ∀ q, η (ι q) = ι' (h_loc_230 q) := RingHom.congr_fun e'
  have d := c r₀ ▸ dvd_of_frequently_pow_dvd η e
  refine ⟨a', pow_mul_mem_of_span_mul_le h', η, sta_101 A P exists_level_compatible_map h' h (h_loc_230 := h_loc_230) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ t => t) e',
    period_isogeny_data_of_smooth_frame a'.tendsto_of_completion_fixed ((IsLocalization.Away.algebraMap_isUnit r₀).map ι') d, fun q => ?_, fun q u => ?_, fun x y E u => ?_, fun T _ f k u => ?_⟩
  · obtain ⟨q₁, e₁⟩ := h'.cp.2.2.1 q
    obtain ⟨k, q₀, e₂⟩ := IsLocalization.Away.surj r₀ q₁
    refine ⟨ι q₀, k, ?_⟩
    convert ((d.trans (sub_dvd_pow_sub_pow _ _ k)).mul_right q).add (e₁.mul_left (ι' (h_loc_230 r₀) ^ k)) using 1
    rw [c, e₀, ← e₂, map_mul, map_pow]; ring
  · obtain ⟨q₀, e₁⟩ := h.cp.2.2.1 q
    simpa using e₁.add (exists_monic_division_degree_bound ι (((etale_reduction_of_etale_coordinates _ R _ δ.transfer_invariant_valuation_predicate.1).2.2.2.1 _ h_loc_230).2 p (etale_localization_away r₀) δ.transfer_invariant_valuation_predicate transfer_invariant_valuation_predicate q₀ (h'.cp.2.2.2 _
      (by simpa [c] using u.sub (dvd_of_frequently_pow_dvd η e₁)))))
  · have := (h.on _ _ _).1 u
    rw [RingHom.comp_assoc, e'] at this
    exact (h'.on _ _ _).2 this
  · have u₀ : IsUnit ((f.comp ι) r₀) := period_isogeny_data_of_smooth_frame k u (dvd_sub_comm.1 (dvd_of_frequently_pow_dvd f e))
    obtain ⟨f', e₁, h_loc_9338⟩ := lift tendsto_of_completion_fixed h' k (IsLocalization.Away.lift r₀ u₀)
    refine ⟨f', paired_splitting_comparison tendsto_of_completion_fixed h k ?_, fun g u => h_loc_9338 g (IsLocalization.ringHom_ext (Submonoid.powers r₀) ?_)⟩
    · rw [RingHom.comp_assoc, e', ← RingHom.comp_assoc, e₁, IsLocalization.Away.lift_comp]
    · rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, ← e', ← RingHom.comp_assoc, u]
theorem exists_coordinate_lift_preimage (tendsto_of_completion_fixed : modular_matrix_condition_9) (ring_condition_of_valuation : number_field_local_estimate) (new : arithmetic_valuation_condition_2) (is_adic_complete_of_cauchy_limits : valuation_height_condition_6) {φ : W.S j →+* R} {g} (exists_unique_adic_variable_lift : φ.Etale) (is : OrderedFamilyIso (W.P j) W.𝒬 φ g) {x : R →+* v.V}
    (t : W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v (x.comp φ))) : ∃ a ∈ W.local_section_set v 3, ∃ (ψ : R →+* a.R) (x' : a.R →+* v.V), x'.comp ψ = x ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - ψ r₀) ∧
      (∀ ξ y E, a.power_series_evaluation_condition ξ y E ↔ W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v (ξ.comp ψ)).comp φ) ∧ E = g.map (valuation_nat_eq_one_of_comap_eq v (ξ.comp ψ)) * W.E j y) ∧
      ∀ b, a.t b = ψ (φ ((W.P j).t b)) ∧ PeriodGrowthBounds (W.P j) (ψ.comp φ) (g.map ψ) (a.d b) (a.A b) := by
  obtain ⟨Q, _, δ, η, x', rfl, logarithmic_error_bound_1, eg, c, rfl, t', k⟩ := (new _ _ _ _ W _ H _ A p v P).2.1 3 j _ (ring_condition_of_valuation _ _ _ _ W _ H _ A p v P j).1 _ y R φ g x
    (eventually_distance_bound_of_rationality P (Nat.coprime_one_left p)).2 t exists_unique_adic_variable_lift is rfl
  have c' : ∀ r : δ.S, δ.lam r = η (φ ⟨r, logarithmic_error_bound_1.le r.2⟩) := fun r => (c ⟨r, _⟩).symm
  obtain ⟨a, ι, h⟩ := mk A P tendsto_of_completion_fixed is_adic_complete_of_cauchy_limits δ
  obtain ⟨z, rfl, -⟩ := on tendsto_of_completion_fixed P h t'
  refine ⟨a, pow_mul_mem_of_span_mul_le h, ι.comp η, z, rfl, fun r => ?_, fun ξ y E => (h.on ξ y E).trans (and_congr ⟨fun t r => ?_, fun t r => ?_⟩ (by rw [eg]; rfl)),
    fun b => ?_⟩
  · obtain ⟨q, e⟩ := h.cp.2.2.1 r
    obtain ⟨_, m, e'⟩ := k q
    obtain ⟨r₀, rfl⟩ := (sup_le le_rfl fun _ ⟨r, e⟩ => ⟨_, (c' r).symm.trans e⟩ : η.range ⊔ δ.lam.range ≤ η.range) m
    exact ⟨r₀, by simpa using e.add (dvd_of_frequently_pow_dvd ι e')⟩
  · exact (congrArg (fun z => W.IntegralMatrixHypotheses y r (ξ (ι z) : ℂ)) (c r)).mpr (t ⟨r.1, _⟩)
  · exact (congrArg (fun z => W.IntegralMatrixHypotheses y r (ξ (ι z) : ℂ)) (c' r)).mpr (t ⟨r.1, _⟩)
  · have := h.t b
    rwa [← show η.comp φ = δ.φ from RingHom.ext c, eg] at this
theorem weight_pairing_of_twisted_conjugacy (sat : paired_representation_bounds_empty) (h : BaseChangeCompatibility a δ ι) {f} (co : SmoothCoordinateFrame a i f) : ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale := by
  obtain ⟨s1, -, mul_vec_eq_zero_of_det_ne_zero, -⟩ := sat _ _ _ _ W _ H _ A p v P M R δ a ι h
  obtain ⟨F, exists_unique_adic_variable_lift, upper_half_plane_twist⟩ := a.exists_unique_adic_variable_lift
  set π := Ideal.Quotient.mk (Ideal.span {(p : a.R)})
  let ψ := π.comp (ι.comp δ.φ)
  let f₀ : _ → W.S δ.j := fun l => ⟨_, A.indexed_value_mem l⟩
  let κ := W.κ.codRestrict (W.S δ.j) A.residue_mem_subring
  have r : ∀ l, π (f l) * ψ (f₀ i) = ψ (f₀ l) := fun l => (map_mul π _ _).symm.trans (congrArg π ((mul_vec_eq_zero_of_det_ne_zero f₀ fun _ => rfl).2 i f co l))
  have tez_100 := (r (W.i δ.j)).trans ((congrArg ψ (Subtype.ext (div_self (A.ne_zero_of_order_eq_one _)))).trans (map_one ψ))
  have m : ∀ l, π (f l) ∈ Subring.closure (Set.range fun j => π (f j)) := fun l => Subring.subset_closure ⟨l, rfl⟩
  have monodromy_sup := m (W.i δ.j)
  generalize π (f (W.i δ.j)) = w at tez_100 monodromy_sup
  have fl : ∀ l, π (f l) = w * ψ (f₀ l) := fun l => by rw [← r l]; linear_combination (-π (f l)) * tez_100
  have exists_unimodular_congr_lower_bound_of_diag : ∀ b (T : Subring _), ψ (κ b) ∈ T := fun b T => by
    obtain ⟨z, u⟩ := exists_unimodular_congr_lower_bound_of_diag A P b
    have : (p : a.R) ∣ ι (δ.φ (κ b)) - z := by_contra fun n => by
      obtain ⟨x, y, E, t, k⟩ := s1 _ n
      rw [map_sub, map_intCast] at k
      exact projection_mem_bound v (isUnit_of_dvd_unit (u y _ ((etale_solution_of_power_series h t).exists_residue_specialization δ.mul_mem_both.le (κ b))) k)
    exact ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 this)).trans (map_intCast π z)).symm ▸ intCast_mem T z
  obtain ⟨e, sc⟩ := A.scalar_of_preserves_annihilator δ.j
  let h₀ : W.S δ.j := ⟨_, A.single_mem_weight_space_1 δ.j⟩
  have mU : w ^ e * ψ h₀ ∈ Subring.closure (Set.range fun j => π (f j)) := by
    rw [show h₀ = eval₂ κ f₀ (W.U δ.j) from Subtype.ext (eval₂_comp_left (W.S δ.j).subtype κ f₀ _).symm, eval₂_comp_left, ← sc]
    exact eval₂_mem (fun _ _ => exists_unimodular_congr_lower_bound_of_diag _ _) fun l => (fl l ▸ m l :)
  obtain ⟨-, n', h'⟩ := (A.generated_subring_le_iff (j := δ.j)).1 le_rfl
  have n1 : (N : a.R ⧸ _) * ψ ⟨_, n'⟩ = 1 := by
    rw [← map_natCast ψ, ← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))
  have h1 : ψ h₀ * ψ ⟨_, h'⟩ = 1 := by rw [← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (A.gen _).2.1))
  have e1 : N * w * (w ^ e * ψ h₀) * ψ (⟨_, n'⟩ * f₀ i ^ (e + 1) * ⟨_, h'⟩) = 1 := by
    have := congrArg (· ^ (e + 1)) tez_100
    simp only [map_mul, map_pow, one_pow] at this ⊢
    exact Eq.trans (by ring) ((congrArg₂ (· * ·) (congrArg₂ (· * ·) n1 h1) this).trans (by simp))
  refine ⟨Units.mkOfMulEqOne _ _ e1, mul_mem (mul_mem (natCast_mem _ _) monodromy_sup) mU, ?_⟩
  have le := Subring.closure_mono (Set.subset_insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j)))
  have exists_uniform_adjoint_residual_bound : ∀ c c' b, c * c' = N * w * (w ^ e * ψ h₀) → c' ∈ Subring.closure (Set.range fun j => π (f j)) → c * b = 1 →
      b ∈ Subring.closure (insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j))) := fun c c' b u k o => by
    convert mul_mem (le k) (Subring.subset_closure (Set.mem_insert _ _)) using 1
    rw [← u, mul_assoc] at e1
    exact left_inv_eq_right_inv ((mul_comm _ _).trans o) e1
  refine subring_eq_of_generators (i := map (Int.castRingHom (ZMod p))) (ψ := ψ) (map_surjective _ ZMod.intCast_surjective) (ringHom_ext' (RingHom.ext_int _ _) fun b => ?_)
    (A.exists_unique_adic_variable_lift δ.j).1 exists_unique_adic_variable_lift tez_100 (le monodromy_sup) (fun q => Subring.mem_comap.1 (mem_of_generator_closure A _ (fun b => Subring.mem_comap.2 (exists_unimodular_congr_lower_bound_of_diag b _)) (fun l => ?_) (fun c _ b o u => ?_) q)) fun T u u' => Subring.closure_le.2
      (Set.insert_subset (u' _) (Set.range_subset_iff.2 fun l => (fl l).symm ▸ mul_mem u (u' _)))
  · simp only [RingHom.comp_apply, map_X, upper_half_plane_twist, eval₂Hom_X', (h.t b).1, ψ]
  · exact Subring.mem_comap.2 (r l ▸ mul_mem (le (m l)) (exists_uniform_adjoint_residual_bound w (N * _) _ (by ring) (mul_mem (natCast_mem _ _) mU) tez_100) :)
  · have o := (map_mul ψ _ _).symm.trans ((congrArg ψ o).trans (map_one ψ))
    rcases u with rfl | rfl
    · exact exists_uniform_adjoint_residual_bound _ (w * _) _ (by rw [map_natCast]; ring) (mul_mem monodromy_sup mU) o
    · exact exists_uniform_adjoint_residual_bound (ψ h₀) (N * w ^ (e + 1)) _ (by ring) (mul_mem (natCast_mem _ _) (pow_mem monodromy_sup _)) o
omit A P

theorem is_term_grouped_coefficients (conn : valuation_matrix_subring.cocharacter_continuation_condition) (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (etale_reduction_of_etale_coordinates : specialization_differential_valuation) (tendsto_of_completion_fixed : modular_matrix_condition_9) (smo_100 : differential_valuation_condition_2) (ring_condition_of_valuation : number_field_local_estimate) (differentiability_of_modular_condition : smooth_continuity_condition_3) (new : arithmetic_valuation_condition_2) (is_adic_complete_of_cauchy_limits : valuation_height_condition_6) (exists_level_compatible_map : valuation_product_condition_3)
    (sat : paired_representation_bounds_empty) : card_common_zeros_le_of_not_dvd := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  refine ⟨?_, fun g m x y E t => ?_, fun e i y e0 c k => ?_, ?_⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    exact exists_column_choice_for_det_product A P etale_reduction_of_etale_coordinates tendsto_of_completion_fixed differentiability_of_modular_condition is_adic_complete_of_cauchy_limits exists_level_compatible_map h
  · obtain ⟨j, φ, g₀, h⟩ := ok.2.1 g m
    obtain ⟨a, u, ψ, x', e, k, o, c⟩ := exists_coordinate_lift_preimage A P tendsto_of_completion_fixed ring_condition_of_valuation new is_adic_complete_of_cauchy_limits h.exists_unique_adic_variable_lift.1 h.exists_unique_adic_variable_lift.2 (x := x) ((h.on _ _ _).1 t).1
    have exists_unique_adic_variable_lift : ∀ b, ψ (g.t b) = a.t b := fun b => by rw [(c b).1, (h.t b).1]
    refine ⟨a, u, ψ, x', e, fun b => ⟨exists_unique_adic_variable_lift b, congrFun (((conn s _ _ (W.P j) (ψ.comp φ) (A.exists_unique_adic_variable_lift j).2.1 (period_isogeny_map_1 (A.exists_unique_adic_variable_lift j).2.2.1 (ψ.comp φ)) _
      (valuation_matrix_subring.integral_extension_condition_map_1 h.exists_unique_adic_variable_lift.2.1 ψ)).1 _ (c b).2.1).unique (period_growth_of_dual_coordinates (h.t b).2 ψ fun r => ?_) (c b).2)⟩, k, fun ξ y E => (o ξ y E).trans (h.on _ _ _).symm⟩
    have z : BoundedThetaHom g.t := (funext fun b => (h.t b).1 : g.t = φ ∘ _) ▸ ((etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift j).1).2.2.2.1 _ φ).1.2 h.exists_unique_adic_variable_lift.1
    have := ((aev_100 _ _ _ z).2 g.d g.dt).2 _ ψ ((a.d b).toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) (fun r r' => by
      simp [mul_comm]) r
    simpa [exists_unique_adic_variable_lift, a.dt] using this
  · haveI := residue_field_is_alg_closed_1 v.V
    haveI := (CharP.charP_iff_prime_eq_zero hp.out).2 (prime_cast_residue_eq_zero v)
    obtain ⟨j, ε, t⟩ := (new _ _ _ _ W _ H _ A p v P).1 y ⟨i, c⟩
    have q : ∀ l, residue _ (⟨_, c.2.2.1 l⟩ : v.V) ^ p ^ e = residue _ ⟨_, c.2.2.1 l⟩ := fun l => by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact submodule_bound_of_compatible_valuations.2 (k l)
    have n := A.theta_coordinate_ne_zero t.pow_mul_mem_of_span_mul_le t.le
    have r : ∀ l, residue _ (ε ⟨_, A.indexed_value_mem l⟩) * residue _ (⟨_, c.2.2.1 (W.i j)⟩ : v.V) = residue _ (⟨_, c.2.2.1 l⟩ : v.V) := fun l =>
      (map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext ((congrArg (· * _) (lift_eq_theta_ratio A t (c := ⟨_, A.indexed_value_mem l⟩) rfl)).trans (div_mul_div_cancel₀ n))))
    obtain ⟨R, _, φ, g, z, exists_unique_adic_variable_lift, is, specialize_integer_variables, finite_of_separating_valuations⟩ := A.scalar_tower_of_partial_relations j p e hp.out e0 _ ((residue _).comp ε) (mem_of_generator_closure A (RingHom.eqLocus ((iterateFrobenius _ p e).comp
      ((residue _).comp ε)) ((residue _).comp ε)) (fun b => by
        obtain ⟨z, u⟩ := exists_unimodular_congr_lower_bound_of_diag A P b
        have := (residue_eq_of_prime_dvd_sub (u y _ (t ⟨_, A.residue_mem_subring b⟩))).trans (map_intCast _ z)
        exact (congrArg (iterateFrobenius _ p e) this).trans ((map_intCast _ z).trans this.symm)) (fun l => by
        have := q l
        rw [← r l, mul_pow, q] at this
        exact mul_right_cancel₀ (right_ne_zero_of_mul (r i ▸ reduction_eq_one_iff.2 (by simp [c.2.1]))) this) fun a u b o _ =>
      left_inv_eq_right_inv (a := residue _ (ε a)) ((congrArg (_ * ·) u.symm).trans (by rw [← map_mul, mul_comm, o, map_one]))
        (by rw [RingHom.comp_apply, ← map_mul, ← map_mul, o, map_one, map_one]))
    obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := (smo_100 _ _ φ exists_unique_adic_variable_lift).1 v.V ε z specialize_integer_variables
    obtain ⟨a, u, ψ, x', rfl, w, o, -⟩ := exists_coordinate_lift_preimage A P tendsto_of_completion_fixed ring_condition_of_valuation new is_adic_complete_of_cauchy_limits exists_unique_adic_variable_lift is t
    refine ⟨a, u, x', _, (o _ _ _).2 ⟨t, rfl⟩, fun f => (submodule_bound_of_compatible_valuations (a := x' f ^ p ^ e - x' f)).1 ?_⟩
    obtain ⟨r₀, w⟩ := w f
    rw [map_sub, map_pow, residue_eq_of_prime_dvd_sub (dvd_of_frequently_pow_dvd x' w)]
    exact sub_eq_zero.2 (finite_of_separating_valuations r₀)
  · rintro M a ⟨R, _, δ, ι, h⟩ i f
    exact weight_pairing_of_twisted_conjugacy A P sat h

end finite_scale_index.extended_lie_algebra.uniformized_torsion_subgroup
