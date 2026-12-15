import P.PolynomialFiltrationCondition_M76546
import P.CurvePointVanishingOfFiberHypotheses_M07487
import P.FieldRangeLeOfRatiosGenerate_M62253
import P.ValuationNeighborhoodCondition_M17130

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9.polynomial_map_differential_condition
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial PolynomialMethods.PadicComplexRealization IntegralExtensionTheory IntegralExtensionTheory.IntegralExtension_4
open SiegelGeometry (HomogeneousEliminationData)
open PolynomialMatrix_4 (is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart)
section
variable {B κ μ : Type} {X V : Set B} {θ : B → κ → ℂ}
theorem van_200 [Fintype κ] (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) {K : Subfield ℂ} {δ : ℕ} (n : Countable K) (c : is_relative_polynomial_zero_locus X θ Set.univ δ V)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, HomogeneousEliminationData (σ ∘ θ y) (θ y')) : is_relative_polynomial_zero_locus X θ K δ V := by
  have d := dq B κ V θ K n fun σ s y m => (h σ s y m).imp fun _ u => ⟨m, u.1, u.2⟩
  obtain ⟨𝒢, g, e⟩ := c
  refine ⟨{Q | CommonFormallyEtaleHypersurfaceChart K δ Q ∧ ∀ y ∈ V, eval (θ y) Q = 0}, fun _ q => q.1, Set.ext fun y =>
    ⟨fun m => ⟨(e.le m).1, fun Q q => q.2 y m⟩, fun m => e.ge ⟨m.1, fun P p => ?_⟩⟩⟩
  obtain ⟨⟨k, l, v⟩, -⟩ := g P p
  refine Submodule.span_induction (p := fun Q _ => eval (θ y) Q = 0) (fun Q q => m.2 Q ⟨⟨⟨k, l, q.1⟩, q.2.1⟩, q.2.2⟩) (map_zero _)
    (fun _ _ _ _ a b => ?_) (fun _ _ _ a => ?_) (d k P v fun x u => (e.le u).2 P p)
  · rw [map_add, a, b, add_zero]
  · rw [smul_eval, a, mul_zero]
theorem homogeneous_elimination_of_smul {p : B → μ → ℂ} (h : PositiveTraceInvolution X θ p) {x y : B} (u : x ∈ X) (v : y ∈ X) {τ : ℂ} (e : p x = τ • p y) : HomogeneousEliminationData (θ x) (θ y) := by
  obtain ⟨-, t, n, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h x u
  have a := (projection_eq_of_bracket_eq_zero x u).2 p2
  have b := (projection_eq_of_bracket_eq_zero x u).1
  simp only [e, fun i => is_admissible_matrix.homogeneous_ideal_vanishes_smul (p1 i) τ (p y)] at p2 b
  refine ⟨θ y t / θ x t, div_ne_zero ((projection_eq_of_bracket_eq_zero y v).2 (right_ne_zero_of_mul p2)) a, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a]
  exact mul_right_cancel₀ p2 (by linear_combination τ ^ n * θ x t * (projection_eq_of_bracket_eq_zero y v).1 i - θ y t * b i)
theorem eventually_exists_fixed_witness (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) (x : κ → ℂ) : eval (σ ∘ x) P = σ (eval x P) := by
  have := map_eval σ.toRingHom x P
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (h n)] at this
  exact this.symm
end
theorem countable_of_number_field_bound {d : ℕ} {K : IntermediateField ℚ ℂ} (h : complex_intermediate_field_bound d K) : Countable K.toSubfield := by
  obtain ⟨m, t, L, -, h1, -, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (Set.range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact this
theorem affine_relation_arithmetic_action {D : IsHypersurfacePresentation} {κ : Type} {r k l : ℕ} {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {θ' : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ} {Θ a} (ch : HomogeneousConePresentation D θ θ' Θ k l a)
    {σ : ℂ ≃+* ℂ} (s : ∀ m i, σ ((a m).coeff i) = (a m).coeff i) {x y y'} (u : x ∈ D.X) (v : y ∈ D.X) (v' : y' ∈ D.X)
    (p : HomogeneousEliminationData (σ ∘ θ y) (θ x)) (e : (σ ∘ ·) '' con_100 D.L D.y₀ θ' {y} = con_100 D.L D.y₀ θ' {y'}) : HomogeneousEliminationData (σ ∘ θ y) (θ y') := by
  rw [ch.cone y v, ch.cone y' v'] at e
  obtain ⟨_, rfl, t, -, e : σ ∘ Θ y = _⟩ := e.le ⟨Θ y, ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩, rfl⟩
  obtain ⟨⟨c, c0, p⟩, ⟨s₁, -, e₁⟩, s₂, s0, e₂⟩ := And.intro p (And.intro (ch.par y v) (ch.par x u))
  obtain ⟨j, z : Θ x j ≠ 0⟩ := Function.ne_iff.1 (ch.inv x u).1
  obtain ⟨c', c1, p'⟩ := homogeneous_elimination_of_smul ch.inv u v' (τ := c ^ k * (σ s₁ * σ (Θ y j) ^ l) / (s₂ * Θ x j ^ l) * t) (by
    rw [mul_smul, ← e]
    refine funext fun i => ?_
    have a1 : eval (θ y) (a (i, j)) = s₁ * (Θ y i * Θ y j ^ l) := congrFun e₁ (i, j)
    have a2 : eval (θ x) (a (i, j)) = s₂ * (Θ x i * Θ x j ^ l) := congrFun e₂ (i, j)
    rw [p, is_admissible_matrix.homogeneous_ideal_vanishes_smul (ch.hom.2 _), eventually_exists_fixed_witness σ (s _), a1, map_mul, map_mul, map_pow] at a2
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero s0 (pow_ne_zero l z)), Function.comp_apply]
    linear_combination -a2)
  exact ⟨c' * c, mul_ne_zero c1 c0, by rw [p', p, smul_smul]⟩

theorem scale_dominates_trace_sum_mul (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (lv : finite_scale_index.F.CanonicalHeights_1) (fr : RationalBoxApproximation.weighted_irreducibility_automorphism_condition) (ho : RationalBoxApproximation.analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) (intermediate_valuation_condition_holds_2 : intermediate_valuation_condition_3) (dim : continuous_differential_condition_4) : complexity_derivative_condition :=
    fun D M κ _ θ 𝒯 _ _ B r θ' Θ k l a ζ b C infinite_place_bounds_1 ch evr_100 blm_100 def_100 par_102 al co exists_alg_equiv_of_fixed_values h Λ u g V δ d e K e0 f ⟨T, t1, t2⟩ st => by
  obtain ⟨-, h⟩ := h Λ u g V ⟨T, fun f m => (t1 f m).imp fun _ => And.right, t2⟩
  have level_coordinate_comparison : V ⊆ D.X := fun y m => (t2.le m).1
  obtain ⟨d0, K', f', z', transfer_of_algebraic_independent_images, rk⟩ := exists_bounded_number_field_extension f al
  have exists_invariant_of_bounded_degree : ∀ m i, (a m).coeff i ∈ K' := fun m i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have exi_122 : 0 < b := by omega
  obtain ⟨group_action_of_lie_data, ω, o, n, h⟩ := h δ _ (b * e) K' (Nat.mul_pos exi_122 e0) f' z' (van_200 dq (K := K'.toSubfield) (countable_of_number_field_bound f') (F.bounded_polynomial_family_univ lv fr ho zero_free_polydisc_iff_ring_bifiltration B
    ⟨T, fun f m => (t1 f m).imp fun _ z => ⟨z.1, z.2.1, z.2.2, fun γ i => z.2.3 γ (u i), z.2.4⟩, t2⟩) fun σ s y m =>
      let ⟨y', m', q⟩ := st σ (fun z i => s z (transfer_of_algebraic_independent_images i)) y m
      let ⟨_, homogeneous_relation_matrix, p⟩ := exists_alg_equiv_of_fixed_values σ (s ζ z') y (level_coordinate_comparison m)
      ⟨y', m', affine_relation_arithmetic_action ch (fun j i => s _ (exists_invariant_of_bounded_degree j i)) homogeneous_relation_matrix (level_coordinate_comparison m) (level_coordinate_comparison m') p q⟩)
  have o' := exists_exponential_counting_parameters (c' := exists_ring_maps_with_nilpotent_images 3 b * (C δ (b * e) + C δ 1 + 1) ^ b) d0 exi_122 e0 o (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))
  refine ⟨group_action_of_lie_data, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow exi_122.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => intermediate_valuation_condition_holds_2 _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) transfer_of_algebraic_independent_images rk blm_100
    ((Fintype.card_fin r).trans_le def_100) (tez_100.trans blm_100) par_102 evr_100 analytic_tensor_entry fun j i => ⟨ch.hom.2 _, exists_invariant_of_bounded_degree _⟩
  refine ⟨⟨_, polynomial_family_mono ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.singular_etale_chart_rename (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    invariant_period_coefficient _ (fun y m => ⟨twm_100 m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (curve_point_vanishing_of_fiber_hypotheses ch (twm_100 m) c v.2).1 (p2 c y m))⟩) fun Y mixed_anticommutator_eq_scaled_delta y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((mixed_anticommutator_eq_scaled_delta m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C δ 1 * (d * b) ≤ exists_ring_maps_with_nilpotent_images 3 b * (C δ (b * 1) + C δ 1 + 1) ^ b * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (padic_polynomial_transform b))
      (le_trans (by omega) (Nat.le_self_pow exi_122.ne' _)))
  exact_mod_cast Nat.pow_le_pow_left this infinite_place_bounds_1

end PolynomialMethods.ArithmeticPolynomials_9.polynomial_map_differential_condition
