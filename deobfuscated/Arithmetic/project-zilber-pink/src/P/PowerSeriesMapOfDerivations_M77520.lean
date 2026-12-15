import P.GeneralTypeFiniteSupCondition_M36181
import P.ExistsBranchedFibersAndPullback_M12612
import P.LeExpandedBoundOfLevelLe_M09462
import P.PadicComplexValuation_M67588

set_option autoImplicit false
namespace ArithmeticAlgebra.H.ProjectivePolynomial
open MvPolynomial PolynomialMethods PolynomialMethods.AckermannBounds_1
open PolynomialMethods.K (coordinate_row_pairing o097893)

theorem homogeneous_frobenius_lift {κ : Type} [Fintype κ] {R : ℕ} (b : 1 ≤ R) {q : Ideal (MvPolynomial κ ℂ)} (k : q = Ideal.span {f ∈ q | ZeroFreePolydisc R f}) :
    bounded_automorphy_condition R fun x : κ → ℂ => ∀ f ∈ q, eval x f = 0 := fun _ x _ x' u h => by
  obtain ⟨ι, j, e⟩ : ∃ ι : κ → WeightedAutomorphyFactor.ι ℂ (κ → ℂ), Function.Injective ι ∧ ∀ (a : κ → ℂ) f, ev a (rename ι f) = eval a f :=
    ⟨fun i => (i, ()), fun _ _ => congrArg Prod.fst, fun a f => eval_rename _ _ f⟩
  have : Ideal.span {f ∈ q | ZeroFreePolydisc R f} ≤ RingHom.ker (eval x') := Ideal.span_le.2 fun f ⟨i, p⟩ => by
    have : ev x (rename ι f) = ev x (C 0) ↔ ev x' (rename ι f) = ev x' (C 0) := u _ _ (zero_free_polydisc_rename j p) (zero_free_polydisc_const (zero_is_dependent b))
    rw [e, e, ev, ev, eval_C, eval_C] at this
    exact this.1 (h f i)
  exact fun f i => this (k.le i)
theorem minimal_prime_component_bound (eval_eq_zero_of_mapped_theta_vanishing : K.minimal_prime_count_and_generator_bounds) {κ : Type} [Fintype κ] {R : ℕ} {S T : (κ → ℂ) → Prop} (b : ContainsSpecialLinear_1 R) (c : Fintype.card κ ≤ R) (d : bounded_automorphy_condition R S) {q}
    (o : q ∈ (vanishingIdeal ℂ {x | S x}).minimalPrimes) (e : ∀ x, T x ↔ S x ∧ ∀ f ∈ q, eval x f = 0) : bounded_automorphy_condition (A 9 R) T := by
  have k := ((eval_eq_zero_of_mapped_theta_vanishing Unit κ R (fun p => S p.2) () b (Nat.zero_le _) c fun _ _ _ _ u => d _ _ _ _ (equiv_snd_1 u)).2 q (.inr o)).2 (·.elim)
  have l := le_expanded_bound_of_level_le 9 R
  generalize A 9 R = R' at k l ⊢
  exact fun _ x _ x' u h => (e x').2 ⟨d _ _ _ _ (K.P.eqv_mono u l) ((e x).1 h).1, homogeneous_frobenius_lift (le_trans (K.P.exists_rescaled_parameter_bounds b) l) k _ _ _ _ u ((e x).1 h).2⟩
theorem power_series_map_of_derivations (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (eval_eq_zero_of_mapped_theta_vanishing : K.minimal_prime_count_and_generator_bounds) : general_type_finite_sup_condition := fun P κ _ X θ 𝒯 _ _ _ m b c y z d =>
  let ⟨_, o, e⟩ := exists_prime_vanishing_ideal_1 n1 (exists_bounded_integer_kernel_generators P κ X θ 𝒯 m).1 y z
  minimal_prime_component_bound eval_eq_zero_of_mapped_theta_vanishing b c d o e
theorem coordinate_dependence_of_integral_order {ι : Type} [Fintype ι] {x : ι → ℂ} {R : ℕ} (b : ContainsSpecialLinear_1 R) (h : differentiable_function_integral_estimate.ConjugateIntegralOrder x R R) (i) : is_dependent_over_set (A 9 R) (x i) := by
  obtain ⟨k, _, y, l, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  obtain ⟨n, n0, a, P, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := small (x := y i) l ((Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (y j))
    (Finset.mem_univ i)).trans (((div_le_iff₀ p).1 t).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) R.cast_nonneg)))
  have g : ContainsSpecialLinear_1 (A 8 R) := b.trans (le_expanded_bound_of_level_le 8 R)
  have u : is_dependent_over_set (A 8 R) ((n : k) * y i) := ⟨P, p0, p1.trans (le_expanded_bound_of_level_le 8 R), fun j => (p2 j).trans (Int.ofNat_le.2 (o097893 (coordinate_row_pairing b) _ 8)), projection_eq_of_bracket_eq_zero⟩
  have v : is_dependent_over_set (A 8 R) ((n : ℤ) : k) := exists_int_eq_coordinate ((Nat.abs_cast n).trans_le (Int.ofNat_le.2 (a.trans (o097893 (coordinate_row_pairing b) _ 8)))) (le_trans (by decide) g)
  have w := is_dependent_over_set_mono_1 (dependent_mul (dependent_inv v) u (le_trans (by decide) g)) ((special_linear_small_rank g).trans_eq (iterate_bound_add 1 8 R))
  rw [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0)] at w
  exact e i ▸ K.P.dependent_map (algebraMap k ℂ) w

end ArithmeticAlgebra.H.ProjectivePolynomial
