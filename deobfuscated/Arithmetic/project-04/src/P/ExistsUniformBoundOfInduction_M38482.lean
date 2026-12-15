import P.EtaleSolutionProductRatio_M43977
import P.ExistsUniformLocalOscillationBound_M88464

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.DifferentialFieldExtensions
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set Filter Module
open Fintype (card)
open DynamicalSetting_1 (base_field)
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
def H (n m : ℕ) : Prop := lie_valuation_induction fun k K _ _ _ => ∀ [Algebra base_field k], extension_valuation_condition base_field k → GeometricReductionHypotheses k K → Algebra.trdeg k K = n → GeneralType_1 k K → Ari_100 k K m
theorem rat_func_derivation_identity (sub : parabolic_automorphism_condition) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (tow : valuation_intermediate_condition) [CharZero k] [IsScalarTower k F K] [Algebra base_field k] (q : extension_valuation_condition base_field k) {z : σ → K} (f : OrthogonalTripotentDecomposition z D)
    (bounded_analytic_chart_of_prime : GeometricReductionHypotheses k K) (gt : GeneralType_1 k K) (g : GeometricReductionHypotheses F K) {d μ m : ℕ} (m0 : 0 < m) (h : H d m) (e : Algebra.trdeg F K = d) (B : PolarizedPeriodData F D μ) :
    Ari_100 k K (2 * μ + 2) ∨ NondegenerateAdjointRepresentation F D d ((2 * μ + 2) * m * d + 1) := by
  obtain ⟨w, wei_121, N, is_compatible_lie_extension, h_loc_12717, B⟩ := B
  letI : Algebra base_field F := ((algebraMap k F).comp (algebraMap base_field k)).toAlgebra
  haveI : IsScalarTower base_field k F := .of_algebraMap_eq fun _ => rfl
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  have T := tow k F K q f.fg bounded_analytic_chart_of_prime σ z D (2 * μ + 1) w f wei_121 (box_mono_2 (((scaled_ratio_mem_valuation_subring k F K _ N).2 B).1 (2 * μ + 1) _ (by nlinarith)) (theta_addition_pow_le _ _))
  rcases d.eq_zero_or_pos with rfl | d0
  · refine .inl (T.1 fun x => ?_)
    have : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    exact IntermediateField.mem_bot.1 (g x (this.isAlgebraic x))
  · have pol_113 : GeneralType_1 F K := sub k F K K (.id k K) gt (extension_valuation_condition.top F f.fg)
      ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin F _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k K)))⟩
    obtain ⟨u, hu⟩ := T.2 gt m m0 d (h F K (q.trans (extension_valuation_of_box B)) g e pol_113) e
    refine .inr ⟨_, w * (u + 1), by positivity, ?_, lt_of_lt_of_le ?_ (hu (d * (u + 1)))⟩
    · have : u ≤ w * (u + 1) := by nlinarith
      calc _ = (2 * μ + 2) * m * d * (w * (u + 1)) + u := by ring
        _ ≤ (2 * μ + 2) * m * d * (w * (u + 1)) + w * (u + 1) := Nat.add_le_add_left this _
        _ = _ := by ring
    · rw [mul_left_comm]
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d0.ne').trans_le (exi_103 _ _)
end
theorem exists_uniform_bound_of_induction (sub : parabolic_automorphism_condition) (box : intermediate_ideal_condition_2) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (uniform_algebra_bounds_of_dehomogenization : ideal_extension_condition) (tow : valuation_intermediate_condition) (n m : ℕ) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∃ C, ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra base_field k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), extension_valuation_condition base_field k → OrthogonalTripotentDecomposition z D → GeometricReductionHypotheses k K → GeneralType_1 k K →
    GeometricReductionHypotheses F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, PolarizedPeriodData F D μ → NondegenerateAdjointRepresentation F D d μ → ∃ l > 0, l ≤ C * μ ∧ Ari_100 k K l := by
  obtain ⟨c, hc⟩ := rational_function_derivation_identity box scaled_ratio_mem_valuation_subring uniform_algebra_bounds_of_dehomogenization n
  induction s with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero⟩
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a, a = 1 + 2 * c := ⟨_, rfl⟩
    refine ⟨2 * a + 2 + C * ((2 * a + 2) * m * n + 1 + a), fun k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f bounded_analytic_chart_of_prime gt g d derivative_transformed_section exi_145 e μ mu_ne_zero B L => ?_⟩
    obtain ⟨E, period_growth_condition_1, ⟨d', exists_continuous_polynomial_divided_difference, e'⟩, B'⟩ := hc k F K σ z D f gt g d μ exi_145 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : PolarizedPeriodData E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases rat_func_derivation_identity sub scaled_ratio_mem_valuation_subring tow q f bounded_analytic_chart_of_prime gt period_growth_condition_1 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), r⟩
    · obtain ⟨l, analytic_at_of_local_condition, t, r⟩ := hC k E K σ z D q f bounded_analytic_chart_of_prime gt period_growth_condition_1 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le mu_ne_zero (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, analytic_at_of_local_condition, t.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), r⟩
theorem uniform_extension_valuation_bound : UniformBounds_1.arithmetic_function_family_of_smoothness := fun exists_homogeneous_of_bounded_polynomial sub box scaled_ratio_mem_valuation_subring uniform_algebra_bounds_of_dehomogenization tow homogeneous_descent_of_ratio_generation field_tower_polynomial_criterion n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ d < n, H d m := by
    choose! M M0 hM using ih
    have p := Finset.prod_pos fun d (h : d ∈ Finset.range n) => M0 d (Finset.mem_range.1 h)
    exact ⟨_, p, fun d h k K _ _ _ _ _ a b c e => arithmetic_family_of_dvd_1 uniform_algebra_bounds_of_dehomogenization (hM d h k K a b c e) (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)) p⟩
  obtain ⟨C, hC⟩ := exists_uniform_bound_of_induction sub box scaled_ratio_mem_valuation_subring uniform_algebra_bounds_of_dehomogenization tow n m m0 hm (n + 1)
  obtain ⟨t, ht'⟩ : ∃ t, t = 2 * (C + 1) * ((n + 1) * (n + 3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by subst ht'; positivity
  obtain ⟨m₁, m1, h₁⟩ := field_tower_polynomial_criterion n ((n + 1) * t ^ n)
  have pos : 0 < m₁ * (2 * C).factorial := by positivity
  refine ⟨_, pos, fun k K _ _ _ _ _ q g e gt => ?_⟩
  have ex : ∃ l, 0 < l ∧ Ari_100 k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (uniform_algebra_bounds_of_dehomogenization k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (uniform_algebra_bounds_of_dehomogenization k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨analytic_at_of_local_condition, lv⟩, exi_136⟩ : ∃ l, (0 < l ∧ Ari_100 k K l) ∧ ∀ l', 0 < l' ∧ Ari_100 k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := id lv
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := exists_primitive_residue_multiple _ (homogeneous_descent_of_ratio_generation k K f.fg σ z D f q l u u0 hu)
  rw [hc] at hr hs
  have a : u ∈ ThetaAdditionLaw D l := mem_valuation_submodule_iff.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (one_le_height _ _))
  have b : ∀ i, z i * u ∈ ThetaAdditionLaw D l := fun i => mem_valuation_submodule_iff.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (log_height_le_of_comparison _ _ i) (dot_one_pos_of_nonneg _ _).le)
  let ε := (Fintype.equivFinOfCardEq hc).symm
  rcases lie_102 (Fin.cons (r / s) (z ∘ ε) : Fin (n + 1) → K) _ _ (uniform_algebra_bounds_of_dehomogenization k K f.fg σ z D f _).1 (t ^ n) _ (mul_ne_zero u0 s0) (theta_addition_law_mul a hs) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact theta_addition_law_mul a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact theta_addition_law_mul (b _) hs) (theta_addition_pow_le _ _) with p | p <;> rw [Fintype.card_fin] at p
  · have v := Nat.lt_mul_div_succ l (show 0 < 2 * (C + 1) by positivity)
    have v' := Nat.mul_div_le l (2 * (C + 1))
    generalize l / (2 * (C + 1)) = Q at v v'
    obtain ⟨l', p0, p1, p2⟩ := hC k k K σ z D q f g gt g n n.lt_succ_self le_rfl e (Q + 1) Q.succ_pos
      ⟨l, analytic_at_of_local_condition, l, analytic_at_of_local_condition, Nat.le_mul_of_pos_left _ Q.succ_pos, (scaled_ratio_mem_valuation_subring k k K _ l).1 fun h => u0 (by simpa [h] using a)⟩
      ⟨(n + 1) * t ^ n * (l + ((n + 1) * l + 1)), t ^ (n + 1), by positivity, by
        have y : l + ((n + 1) * l + 1) ≤ (n + 3) * l := by nlinarith
        calc _ ≤ (n + 1) * t ^ n * ((n + 3) * (2 * (C + 1) * (Q + 1))) := by gcongr; exact y.trans (by gcongr)
          _ = (Q + 1) * (t ^ n * (2 * (C + 1) * ((n + 1) * (n + 3)))) := by ring
          _ = _ := by rw [← ht', ← _root_.pow_succ], by
        rw [exi_111, span_eq, ← pow_mul, mul_comm (n + 1) n, pow_mul]
        exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) n.succ_ne_zero).trans_le p⟩
    have := (exi_136 l' ⟨p0, p2⟩).trans p1
    exact arithmetic_family_of_dvd_1 uniform_algebra_bounds_of_dehomogenization lv ((Nat.dvd_factorial analytic_at_of_local_condition (by nlinarith)).mul_left _) pos
  · refine arithmetic_family_of_dvd_1 uniform_algebra_bounds_of_dehomogenization (h₁ k K _ ?_ e g p gt) (dvd_mul_right _ _) pos
    rw [Fin.range_cons, ε.surjective.range_comp, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
end UniformBounds_1.DifferentialFieldExtensions
