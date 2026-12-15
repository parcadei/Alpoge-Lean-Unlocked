import P.SumSqNormInnerMatrixMulVecEq_M52267
import P.CubicSplittingBound_M23170

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
section
variable {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {Λ : growth_subalgebra.IntegralLieBracketBasis l}
theorem exists_of_even_theta_bounds (σ : growth_subalgebra.Std H) (F : Type) [Field F] [CharZero F] : growth_subalgebra.PairedRepresentationBounds H F :=
  σ.g_of_lefschetz_and_symmetric_operators le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem inv_mem_and_mul_inv (σ : growth_subalgebra.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : transform_compatible n F} (h : g ∈ growth_subalgebra.G H Λ A) :
    g⁻¹ ∈ growth_subalgebra.G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  obtain ⟨g', a, b, c⟩ := (exists_of_even_theta_bounds σ F).exists_right_inverse_mem h
  rw [inv_eq_right_inv b]
  exact ⟨a, b, c⟩
theorem map_mem_growth_subalgebra {R R' : Type} [CommRing R] [CommRing R'] (h2 : IsUnit (2 : R)) (φ : R →+* R') {A : Subring R} {A' : Subring R'}
    (hA : ∀ a ∈ A, φ a ∈ A') {g : transform_compatible n R} (h : g ∈ growth_subalgebra.G H Λ A) : g.map φ ∈ growth_subalgebra.G H Λ A' :=
  (sup_le (growth_subalgebra.cubic_splitting_bound fun ν u a b => Submonoid.mem_comap.2 ((growth_subalgebra.map_end_pow_apply φ ν u).symm ▸ growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem ν (hA _ a) (hA _ b))))
    (growth_subalgebra.root_submonoid_le fun i a b x c => Submonoid.mem_comap.2 ((growth_subalgebra.map_matrix_generator φ h2 i x).symm ▸ growth_subalgebra.root_element_mem_1 a b (hA _ c))) :
      growth_subalgebra.G H Λ A ≤ (growth_subalgebra.G H Λ A').comap φ.mapMatrix) h
end
section
variable {p n : ℕ} (e : Loc p)
def Loc.I (g : transform_compatible n e.K) : Prop := ∀ i j, g i j ∈ e.W
def Loc.S (g : transform_compatible n e.K) : Prop := ∀ i j, e.v.ν (g i j).1 < 1
variable {e} {g g' : transform_compatible n e.K}
theorem Loc.I.mul (h : e.I g) (h' : e.I g') : e.I (g * g') := fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem Loc.I.pow (h : e.I g) (k : ℕ) : e.I (g ^ k) := by
  induction k with
  | zero => exact fun i j => by rw [pow_zero, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  | succ k ih => exact pow_succ g k ▸ ih.mul h
theorem Loc.S.i (h : e.S g) : e.I g := fun i j => (e.valuation_le_pow_of_mem_pow _).2 (h i j).le
theorem Loc.S.mul (h : e.I g) (h' : e.S g') : e.S (g * g') := fun i j => e.weight_lt_of_boundary_bound.1 (by
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => e.weight_lt_of_boundary_bound.2 ?_
  rw [Subfield.coe_mul, map_mul]
  exact (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.valuation_le_pow_of_mem_pow _).1 (h i k))).trans_lt (h' k j))
theorem Loc.exists_fixed_tripotent_of_idempotent (e : Loc p) {m : ℕ} (h : m.Coprime p) : e.v.ν m = 1 := by
  obtain ⟨_, j, hj⟩ := e.cp
  rw [hj, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h.symm]
theorem Loc.exists_rescaled_parameter_bounds (e : Loc p) (h : 2 < p) : IsUnit (2 : e.W.toSubring) := by
  have : e.v.ν 2 = 1 := by exact_mod_cast e.exists_fixed_tripotent_of_idempotent ((Nat.coprime_primes Nat.prime_two e.v.hp.1).2 h.ne)
  exact IsUnit.of_mul_eq_one ⟨2⁻¹, (e.valuation_le_pow_of_mem_pow _).2 (show e.v.ν 2⁻¹ ≤ 1 by rw [map_inv₀, this, inv_one])⟩
    (Subtype.ext (mul_inv_cancel₀ two_ne_zero))
theorem Loc.exists_multiple_of_eigenvalue_mem (e : Loc p) (n : ℕ) : ∃ f : transform_compatible n e.K → Fin n × Fin n → Fin p, ∀ g g', e.I g → e.I g' → g.map e.σ = g →
    g'.map e.σ = g' → f g = f g' → e.S (g - g') := by
  haveI := Fact.mk e.v.hp.1
  have : ∀ a : e.K, ∃ r : Fin p, a ∈ e.W → e.σ a = a → e.w.V.valuation (a - (r : ℕ)) < 1 := fun a => by
    by_cases h : a ∈ e.W ∧ e.σ a = a
    · let π := IsLocalRing.residue e.w.V
      have z : ∀ x, π x = 0 ↔ e.w.V.valuation x < 1 := fun x =>
        (IsLocalRing.residue_eq_zero_iff x).trans (e.w.V.valuation_lt_one_iff x)
      haveI : CharP (IsLocalRing.ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero e.v.hp.1).2
        ((map_natCast π p).symm.trans ((z p).2 e.w.lt))
      have h1 : π ⟨a, h.1⟩ ^ p = π ⟨a, h.1⟩ := by
        rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, z]
        have := (e.v.fr a).2 ((e.valuation_le_pow_of_mem_pow _).1 h.1)
        rw [← e.hK.1, h.2] at this
        exact e.weight_lt_of_boundary_bound.2 this
      obtain ⟨r, hr⟩ : π ⟨a, h.1⟩ ∈ (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField e.w.V)).fieldRange :=
        (bot_le : (⊥ : Subfield _) ≤ _) ((Subfield.mem_bot_iff_pow_eq_self _ p).2 h1)
      refine ⟨⟨r.val, r.val_lt⟩, fun _ _ => (z (⟨a, h.1⟩ - r.val)).1 ?_⟩
      rw [map_sub, map_natCast, ← hr, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
    · exact ⟨⟨0, e.v.hp.1.pos⟩, fun a b => (h ⟨a, b⟩).elim⟩
  choose r hr using this
  refine ⟨fun g i => r (g i.1 i.2), fun g g' a a' b b' c i j => e.weight_lt_of_boundary_bound.1 ?_⟩
  have h1 := hr _ (a i j) (congrFun (congrFun b i) j)
  rw [show r (g i j) = r (g' i j) from congrFun c (i, j)] at h1
  simpa using Valuation.map_sub_lt _ h1 (hr _ (a' i j) (congrFun (congrFun b' i) j))
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e}
theorem witt_lift_action_mul (η η') : (P.exists_congruent_factor η).exists_congruent_factor η' = P.exists_congruent_factor (η * η') := congrArg (WittCoordinateLift.mk P.y · P.E) (Matrix.mul_assoc _ _ _)
theorem witt_lift_one_apply : P.exists_congruent_factor 1 = P := congrArg (WittCoordinateLift.mk P.y · P.E) (Matrix.mul_one _)
theorem fraction_action_mul (g g') : (P.exists_fraction_of_adjoin_eq g').exists_fraction_of_adjoin_eq g = P.exists_fraction_of_adjoin_eq (g * g') := congrArg (WittCoordinateLift.mk P.y P.a) (by
  rw [Matrix.map_mul, Matrix.mul_assoc]; rfl)
theorem fraction_at_one_eq_self : P.exists_fraction_of_adjoin_eq 1 = P := congrArg (WittCoordinateLift.mk P.y P.a) (by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])
theorem EtaleSolution.local_bound_matrix_image (not_countable_image_ball : E.UnitRatioConditions D) {c x h} (a : EtaleSolution P c x h) (u : IsUnit h) {α : transform_compatible D.n ℚ} (k : P.E * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = P.E) : α = 1 := by
  obtain ⟨-, -, Q, ⟨d, -, β, ⟨-, -, β', -, e1, -⟩, -, -, spe_100⟩, -, E₀, on, finite_prime_condition_of_max_valuation_diff⟩ := a
  have h1 : E₀ * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (β * α - β) = 0 := by
    rw [← Matrix.one_mul E₀, ← nonsing_inv_mul h ((isUnit_iff_isUnit_det _).1 u), Matrix.mul_assoc _ h, ← finite_prime_condition_of_max_valuation_diff, Matrix.mul_assoc,
      show integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (β * α - β) = integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (β * α) - integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β from map_sub (Rat.castHom ℂ).mapMatrix _ _, matrix_lift_mul_2, Matrix.mul_sub,
      ← Matrix.mul_assoc Q.E, spe_100, k, sub_self, Matrix.mul_zero]
  have h2 : β * α - β = 0 := Matrix.ext fun i j => congrFun (not_countable_image_ball (fun i => (β * α - β) i j) fun y hy => funext fun k => by
    have := congrFun (((c.fr _ _ _ on).2.1.2.2.1 fun i => integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (β * α - β) i j).1 (funext fun i => congrFun (congrFun h1 i) j) y hy) k
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    simp [complex_structure_intertwine, ad, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mulVec, dotProduct, Matrix.sum_apply]) i
  rw [← Matrix.one_mul α, ← e1, Matrix.mul_assoc, sub_eq_zero.1 h2]

omit [Fact p.Prime] in
theorem exists_intermediate_field_with_indep_generators (grp : even_theta_relations_condition_5) (red : valuation_reduction_principle) (integral_prime_property_1 : box_prime_integrality_condition) (integral_prime_of_group_and_rationality : rational_box_prime_integrality) (exists_generators_and_derivations : exists_compatible_level_operators) : theta_valuation_condition := fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, integral_prime_property_1⟩ := integral_prime_property_1 D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D C g complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, h_loc_13039, exists_alg_equiv_of_fixed_values, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := red p e eg (by omega)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := integral_prime_property_1 p e eg (by omega)
  replace integral_prime_of_group_and_rationality := integral_prime_of_group_and_rationality p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at integral_prime_of_group_and_rationality
  have σ := e.hH.1
  have exists_uniform_adjoint_residual_bound : ∀ a ∈ e.eventual_transform_set, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.eventual_transform_set, CompatibleValuationFamily (P.exists_congruent_factor η) P → ∃! j, j ∈ growth_subalgebra.G e.H ⊤ ⊤ ∧ rational_matrix_point_condition (P.exists_congruent_factor η) (P.exists_fraction_of_adjoin_eq j) := fun η a r =>
    let ⟨_, m, _⟩ := (power_growth_estimate_of_le_pow _ _ _ m0).2.2.1 η a
    ((power_growth_estimate_of_le_pow _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, RationalBoxApproximation P η j → RationalBoxApproximation P η' j' → RationalBoxApproximation P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, witt_lift_action_mul (P := P) _ _ ▸ fraction_action_mul (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, RationalBoxApproximation P η j → RationalBoxApproximation P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.valuation_comparison_of_linear_forms P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := exists_alg_equiv_of_fixed_values
    exact ⟨h_loc_13039.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [witt_lift_action_mul, witt_lift_action_mul, exists_uniform_adjoint_residual_bound _ s'.1, witt_lift_one_apply] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (add_le_mul_add_div _ _ _ _ a).1 _ m
    obtain ⟨k, -, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (add_le_mul_add_div _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (mul_106 ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [mul_106, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.local_bound_matrix_image (exists_generators_and_derivations D _ complexity_select_option e.exi_138).1 u e2, endpoint_order_one, Matrix.one_mul, show (P.exists_congruent_factor _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound _ s'.1), Matrix.mul_one]
  · have hγ := mem_integral_set_of_level_three (e := e) h_loc_13039
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (power_growth_estimate_of_le_pow _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((power_growth_estimate_of_le_pow _ _ _ m).2.2.2.2.1 _ _ _ ((power_growth_estimate_of_le_pow _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have valuation_eval_hom_1 : j ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (inv_mem_and_mul_inv σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (inv_mem_and_mul_inv σ hW).1
    have h_loc_6749 : j.map e.σ = j := by
      have h1 := ((((integral_prime_of_group_and_rationality _).2 _ (((integral_prime_of_group_and_rationality P).2 _ exists_alg_equiv_of_fixed_values).2.1 η s.1)).1 _ _ (((integral_prime_of_group_and_rationality P).2 _ exists_alg_equiv_of_fixed_values).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [witt_lift_action_mul, witt_lift_action_mul, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, exists_uniform_adjoint_residual_bound _ hγ, Matrix.mul_one,
        show ((P.exists_congruent_factor γ).exists_fraction_of_adjoin_eq _).exists_congruent_factor γ⁻¹ = ((P.exists_congruent_factor γ).exists_congruent_factor γ⁻¹).exists_fraction_of_adjoin_eq _ from rfl, witt_lift_action_mul, exists_uniform_adjoint_residual_bound _ hγ, witt_lift_one_apply] at h2
      exact un ⟨s.1, map_mem_growth_subalgebra two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ m : ℕ, RationalBoxApproximation P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ growth_subalgebra.G e.H ⊤ e.W.toSubring, e.I g := fun g h => growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds (by omega)) h
    obtain ⟨f, hf⟩ := e.exists_multiple_of_eigenvalue_mem e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have h_loc_8457 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) h_loc_6749)
    have h3 := Loc.S.mul (I _ (inv_mem_and_mul_inv σ (pow_mem valuation_eval_hom_1 i'.1)).1) (hf _ _ ((I j valuation_eval_hom_1).pow _) ((I j valuation_eval_hom_1).pow _) (h_loc_8457 _) (h_loc_8457 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (inv_mem_and_mul_inv σ (pow_mem valuation_eval_hom_1 i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨valuation_eval_hom_1, h_loc_6749, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), exists_uniform_valuation_bound_of_is_algebraic m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [h_loc_6749] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (inv_mem_and_mul_inv σ valuation_eval_hom_1).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'

end finite_scale_index.RankedValueSpace
