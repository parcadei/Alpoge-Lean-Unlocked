import P.PolynomialFiltrationCondition_M76546
import P.CurvePointVanishingOfFiberHypotheses_M07487
import P.WeightedProductPosAndBound_M69756
import P.ExistsMonicDivisionDegreeBound_M25418
import P.LeExpandedBoundOfLevelLe_M09462

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticPolynomials_9.PolynomialIndex
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial PolynomialMethods.PadicComplexRealization IntegralExtensionTheory
open K (ScaleDominates PadicComplexValuation HasBoundedRelationComplexity coordinate_row_pairing quotient_mem_of_not_exceptional o097893)
theorem degree_bound_of_zero_free {κ μ : Type} [Fintype κ] [Fintype μ] {b : ℕ} {a : μ → MvPolynomial κ ℂ} (h : ∀ m, ZeroFreePolydisc b (a m)) : GeneratedDegreeBound ℂ b (exists_ball_eventually_regular a) := fun j =>
  ⟨rename (·, ()) (a j.1), AckermannBounds_1.zero_free_polydisc_rename (Prod.mk_left_injective ()) (h _), fun y => (eval_rename (·, ()) (fun j => y j.1) _).symm⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem bounded_polynomial_projection (finite_closure_of_mul_sub_mul : K.number_field_valuation_condition_21) {κ : Type} [Fintype κ] {r l b : ℕ} (B : ContainsSpecialLinear_1 b) (c : Fintype.card κ ≤ b) (r1 : r ≤ b) (l1 : l ≤ b)
    {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : ∀ m, ZeroFreePolydisc b (a m)) {Y : (κ → ℂ) → Prop} (d : bounded_automorphy_condition b Y) {𝒢 : Set (MvPolynomial κ ℂ)}
    (g : ∀ P ∈ 𝒢, ZeroFreePolydisc b P) : bounded_automorphy_condition (A 30 b) fun p : Unit × (Fin r → ℂ) => ∃ u, Y u ∧ (∀ (s : ℂ) (P : 𝒢), exists_ball_eventually_regular (fun _ : Unit => P.1) (s • u) = 0) ∧
      ∃ s : ℂ, ¬s = 0 ∧ exists_ball_eventually_regular a u = s • fun m : Fin r × Fin r => p.2 m.1 * p.2 m.2 ^ l := by
  have := finite_closure_of_mul_sub_mul.coordinate_row_pairing B
  have : ScaleDominates (coordinate_row_pairing B) (Fintype.card κ) 0 := ⟨c⟩
  have : ScaleDominates (coordinate_row_pairing B) r 0 := ⟨r1⟩
  have : ScaleDominates (coordinate_row_pairing B) l 0 := ⟨l1⟩
  have := (PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing B) (degree_bound_of_zero_free h)).comp
  have := fun P : 𝒢 => (PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing B) (degree_bound_of_zero_free (a := fun _ : Unit => P.1) fun _ => g _ P.2)).comp
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing B) d).comp
  exact quotient_mem_of_not_exceptional (coordinate_row_pairing B) 30

theorem finite_condition_of_arithmetic_valuation (finite_closure_of_mul_sub_mul : K.number_field_valuation_condition_21) (eval_eq_zero_of_mapped_theta_vanishing : K.minimal_prime_count_and_generator_bounds) (fl : K.power_series_valuation_hypothesis) (arithmetic_valuation_condition_holds : K.arithmetic_valuation_condition) : uniform_polynomial_approximation := by
  rintro D κ _ r θ θ' Θ k l a b _ h B c r1 l1 pa d ⟨𝒢, g, rfl⟩
  have I := ((eval_eq_zero_of_mapped_theta_vanishing Unit (Fin r) _ _ () ((coordinate_row_pairing B).definable_vector_combination 30) (o097893 (coordinate_row_pairing B) _ 30) ((Fintype.card_fin r).trans_le (r1.trans (AckermannBounds_1.le_expanded_bound_of_level_le 30 b)))
    (bounded_polynomial_projection finite_closure_of_mul_sub_mul B c r1 l1 pa d g)).2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  have e : {x : Fin r → ℂ | ∃ u, u ∈ PeriodGrowthBounds D.X θ ∧ (∀ (s : ℂ) (P : 𝒢), exists_ball_eventually_regular (fun _ : Unit => P.1) (s • u) = 0) ∧
      ∃ s : ℂ, ¬s = 0 ∧ exists_ball_eventually_regular a u = s • fun m : Fin r × Fin r => x m.1 * x m.2 ^ l} =
      PeriodGrowthBounds {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0} Θ := Set.ext fun x => by
    constructor
    · rintro ⟨_, ⟨y, u, t, t0, rfl⟩, z, s, s0, e⟩
      obtain ⟨s', s1, e'⟩ := h.par y u
      obtain ⟨j, n⟩ := Function.ne_iff.1 (h.inv y u).1
      have q : ∀ i, s * (x i * x j ^ l) = t ^ k * (s' * (Θ y i * Θ y j ^ l)) := fun i =>
        (congrFun e (i, j)).symm.trans ((is_admissible_matrix.homogeneous_ideal_vanishes_smul (h.hom.2 _) t _).trans (congrArg _ (congrFun e' (i, j))))
      have w : t ^ k * s' * Θ y j ^ l ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ t0) s1) (pow_ne_zero _ n)
      have v : s * x j ^ l ≠ 0 := fun v => mul_ne_zero w n (by linear_combination x j * v - q j)
      refine ⟨y, ⟨u, fun P m s => ?_⟩, _, div_ne_zero w v, funext fun i => ?_⟩
      · have := congrFun (z (s / t) ⟨P, m⟩) ()
        rwa [smul_smul, div_mul_cancel₀ _ t0] at this
      · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v]
        linear_combination q i
    · rintro ⟨y, ⟨u, z⟩, t, t0, rfl⟩
      obtain ⟨s', s1, e'⟩ := h.par y u
      refine ⟨_, ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩, fun s P => funext fun _ => z _ P.2 s, s' / t ^ (l + 1),
        div_ne_zero s1 (pow_ne_zero _ t0), e'.trans (funext fun m => ?_)⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  replace I := (congrArg (fun Z => vanishingIdeal ℂ Z = Ideal.span {f ∈ vanishingIdeal ℂ Z | ZeroFreePolydisc ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 39) f}) e).mp I
  obtain ⟨-, -, η, a1, -, -, a3, -⟩ := fl _ {z | is_dependent_over_set ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 39) z} ((coordinate_row_pairing B).definable_vector_combination 39) fun _ h => h
  have weighted_product_pos_and_bound := fun G : MvPolynomial (Fin r) ℂ => weighted_product_pos_and_bound (c := (coordinate_row_pairing B).arithmetic_function_family_of_intertwining 40) (G := G) arithmetic_valuation_condition_holds a3 (o097893 (coordinate_row_pairing B) _ 60) (o097893 (coordinate_row_pairing B) _ 60)
  refine ⟨η, frame_root_cubic_eq_zero (AckermannBounds_1.is_dependent_over_set_mono_1 a1 ((coordinate_row_pairing B).up (i := 40) (j := 60))), {H | PolynomialExpressionBound (A 60 b) H ∧ ∀ x ∈ PeriodGrowthBounds {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ,
    eval (s • θ y) P = 0} Θ, aeval (fun o => o.elim η x) H = 0}, fun _ h => h.1, Set.ext fun y => and_congr_right fun u =>
      ⟨fun z H m x v => m.2 x ?_, fun z G m s => ?_⟩⟩
  · rw [h.cone y u] at v
    obtain ⟨_, rfl, v⟩ := v
    exact ⟨_, ⟨u, z⟩, v⟩
  have g2 : vanishingIdeal ℂ (PeriodGrowthBounds {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0} Θ) ≤ RingHom.ker (eval (Θ y)) :=
    I.trans_le (Ideal.span_le.2 fun f v => let ⟨H, s, e⟩ := weighted_product_pos_and_bound f v.2
      (e _).1 (z H ⟨s, fun x w => (e x).2 (v.1 x w)⟩ _ ((h.cone y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩)))
  obtain ⟨-, t, j, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h.inv y u
  refine one_smul ℂ (s • θ y) ▸ (exists_branched_fibers_and_pullback G _).2 (fun n o => ?_) 1 one_ne_zero
  have v := homogeneousComponent_isHomogeneous n G
  have z' : ∀ x ∈ {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}, eval (θ x) (homogeneousComponent n G) = 0 :=
    fun x u => (exists_branched_fibers_and_pullback G _).1 (fun s _ => u.2 G m s) n o
  generalize homogeneousComponent n G = G at v z'
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (projection_eq_of_bracket_eq_zero x u).2 z
    rw [is_admissible_matrix.eval_bind_2, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (projection_eq_of_bracket_eq_zero x u).1 i, mul_comm], is_admissible_matrix.homogeneous_ideal_vanishes_smul v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have : eval (Θ y) (bind₁ P G * P t) = 0 := g2 (by
    rintro _ ⟨x, u, s, -, rfl⟩
    exact (is_admissible_matrix.homogeneous_ideal_vanishes_smul ((v.aeval P p1).mul (p1 t)) s _).trans (mul_eq_zero_of_right _ ((map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (z' x u))))))
  exact (is_admissible_matrix.homogeneous_ideal_vanishes_smul v s _).trans (mul_eq_zero_of_right _
    ((key y u p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)))
end PolynomialMethods.ArithmeticPolynomials_9.PolynomialIndex
