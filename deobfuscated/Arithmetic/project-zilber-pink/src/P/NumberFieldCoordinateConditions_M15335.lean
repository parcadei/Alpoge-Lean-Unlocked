import P.ExistsResidueSpecialization_M55265
import P.ValueDirectSumGeLogCard_M62225
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.analytic_slice_decomposition
open RankedValueSpace RankedValueSpace.analytic_slice_decomposition Polynomial
open MvPowerSeries (constantCoeff)
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {W : Type} [CommRing W] {U : RingExtensionWithParameters p W m}

variable (U) in
def base_point_free_map_condition (θ : U.S →+* BasePointFreeForms m W) : Prop := U.determinant_product_equations (constantCoeff.comp θ) θ
variable (U) in
def Num_100 (𝓡 : (U.S →+* BasePointFreeForms m W) → BasePointFreeForms m W → Prop) : Prop := ∃ (h : U.S) (V : RingExtensionWithParameters p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ SurjectiveParabolicLieEndomorphism U V π ∧ ∀ θ u, 𝓡 θ u → base_point_free_map_condition U θ → IsUnit (θ h) → ∃ θ' : V.S →+* BasePointFreeForms m W, θ'.comp π = θ ∧ θ' y = u
variable {𝓡 : (U.S →+* BasePointFreeForms m W) → BasePointFreeForms m W → Prop}

theorem base_point_free_map_condition.exists_nsmul_mem_lattice_span (e2 : ratio_multiplier_analytic_polynomial_condition) (w : FourierJacobiConditions p W) (d : U.auxiliary_matrix_minor) {θ} (h : base_point_free_map_condition U θ) : IsSaturated_1 p θ := fun a ha => by
  obtain ⟨s, s1, s2⟩ := (e2 p W m U w _ (show (constantCoeff.comp θ).comp U.j = _ by
    rw [RingHom.comp_assoc, h.1]; exact MvPowerSeries.constantCoeff_comp_C)).2 θ h a 0
    (Ideal.span_mono (by simp) (mem_span_singleton.2 ha))
  obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 s2
  by_contra h
  refine prime_not_dvd_mul d (a := s) (fun h' => prime_not_dvd_one w.2.2.1.isPrime ?_) h ⟨x, by linear_combination -e⟩
  have := map_dvd (constantCoeff.comp θ) h'
  rw [map_natCast] at this
  exact this.trans s1.dvd

theorem Num_100.homogeneous_ideal_linear_specialization (d : U.auxiliary_matrix_minor) {α : Type} {s : Set α} (hs : s.Finite) (𝓢 : α → (U.S →+* BasePointFreeForms m W) → BasePointFreeForms m W → Prop)
    (h : ∀ a ∈ s, Num_100 U (𝓢 a)) (c : ∀ θ u, 𝓡 θ u → base_point_free_map_condition U θ → ∃ a ∈ s, 𝓢 a θ u) : Num_100 U 𝓡 := by
  haveI := hs.fintype
  choose g V π y h1 h2 h3 using fun a : s => h a a.2
  refine ⟨∏ a, g a, wei_100 V, RingHom.pi π, y, Finset.prod_induction _ (fun x => ¬ (p : U.S) ∣ x) (fun _ _ => prime_not_dvd_mul d) (prime_not_dvd_one d)
    fun a _ => h1 a, ⟨RingHom.ext fun x => funext fun a => RingHom.congr_fun (h2 a).1 x, fun i => funext fun a => (h2 a).2 i⟩,
    fun θ u a b e => ?_⟩
  obtain ⟨i, hi, a⟩ := c θ u a b
  obtain ⟨θ', e1, e2⟩ := h3 ⟨i, hi⟩ θ u a b (isUnit_of_dvd_unit (map_dvd θ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) e)
  exact ⟨θ'.comp (Pi.evalRingHom (fun a => (V a).S) ⟨i, hi⟩), e1, e2⟩

theorem Num_100.pull (w : FourierJacobiConditions p W) (d : U.auxiliary_matrix_minor) {V : RingExtensionWithParameters p W m} {π} (hm : SurjectiveParabolicLieEndomorphism U V π) {h : U.S} (h0 : ¬ (p : U.S) ∣ h)
    (galois_valuation_estimate : ∀ b, ¬ (p : V.S) ∣ b → ∃ a c, ¬ (p : U.S) ∣ a ∧ (p : V.S) ∣ π a - b * c) {𝓢} (g : Num_100 V 𝓢)
    (c : ∀ θ u, 𝓡 θ u → IsUnit (θ h) → ∃ θ' : V.S →+* BasePointFreeForms m W, θ'.comp π = θ ∧ 𝓢 θ' u) : Num_100 U 𝓡 := by
  obtain ⟨b, V', π', y, h1, h2, h3⟩ := g
  obtain ⟨a, x, a0, e⟩ := galois_valuation_estimate b h1
  refine ⟨h * a, V', π'.comp π, y, prime_not_dvd_mul d h0 a0, parabolic_automorphism_comp hm h2, fun θ u r X un => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at un
  obtain ⟨θ', rfl, r'⟩ := c θ u r un.1
  replace e := map_dvd θ' e
  rw [map_natCast, map_sub, map_mul] at e
  obtain ⟨h_arg_7408, rfl, e2⟩ := h3 θ' u r' ⟨by rw [← hm.1]; exact X.1, rfl, fun i => by rw [← hm.2]; exact X.2.2 i⟩
    (isUnit_of_mul_isUnit_left (abs_val_eq_one_of_valuation_eq_one (generic_point_degree_comparison w.2.1).2 un.2 e))
  exact ⟨h_arg_7408, rfl, e2⟩

def ArithmeticProjectorData (N : ℕ) (P : U.S[X]) (y : U.S) (n : ℕ) (θ : U.S →+* BasePointFreeForms m W) (u : BasePointFreeForms m W) : Prop :=
  P.eval₂ θ u = 0 ∧ ¬ (p : BasePointFreeForms m W) ^ N ∣ P.derivative.eval₂ θ u ∧ (p : BasePointFreeForms m W) ^ n ∣ u - θ y

variable (el : polynomial_integrality_principle) (ex : uni_109) (e1 : analytic_polynomial_family_condition_2) (e2 : ratio_multiplier_analytic_polynomial_condition) (w : FourierJacobiConditions p W) (d : U.auxiliary_matrix_minor)

include e1 e2 w d in
theorem exists_valuation_adapted_coordinates (N : ℕ) (P : U.S[X]) (y : U.S) : Num_100 U (ArithmeticProjectorData N P y N) := by
  by_cases h : ∃ θ u, ArithmeticProjectorData N P y N θ u ∧ base_point_free_map_condition U θ
  swap
  · exact .homogeneous_ideal_linear_specialization d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) fun θ u a b => (h ⟨θ, u, a, b⟩).elim
  obtain ⟨measure_parameter, u₀, ⟨a1, a2, a3⟩, le_one_sub_inv_mul⟩ := h
  have map_polynomial_coefficients_2 : comm_ring_condition p (BasePointFreeForms m W) := generic_point_degree_comparison w.2.1
  have n1 : ¬ (p : U.S) ^ N ∣ P.derivative.eval y := fun e => a2 (by
    have a := map_dvd measure_parameter e
    have b := a3.trans (sub_dvd_eval_sub u₀ (measure_parameter y) (P.derivative.map measure_parameter))
    rw [eval_map, eval_map, eval₂_hom] at b
    rw [map_pow, map_natCast] at a
    simpa using dvd_add a b)
  obtain ⟨a, c, hc, c0⟩ := exists_maximal_power_factor ⟨N, n1⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = a + r + 1 := Nat.exists_eq_add_of_lt (not_le.1 fun e => n1 (hc ▸ (pow_dvd_pow _ e).mul_right c))
  obtain ⟨H, hH⟩ := binomExpansion (P.map C) (C y) (C ((p : U.S) ^ (a + r + 1)) * X)
  have T : ∀ (θ : U.S →+* BasePointFreeForms m W) v, P.eval₂ θ (θ y + p ^ (a + r + 1) * v) = θ (P.eval y) +
      p ^ (a + (a + r + 1)) * (θ c * v + p * (C ((p : U.S) ^ r) * H * X ^ 2).eval₂ θ v) := fun θ v => by
    have := congrArg (eval₂ θ v) hH
    rw [derivative_map, eval_map, eval_map, eval_map, eval₂_hom, eval₂_hom, hc, ← comp, eval₂_comp] at this
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] at this ⊢
    simp only [map_mul, map_pow, map_natCast] at this ⊢
    linear_combination this
  generalize C ((p : U.S) ^ r) * H * X ^ 2 = Q at T
  obtain ⟨b, hb⟩ : (p : U.S) ^ (a + (a + r + 1)) ∣ P.eval y := prime_pow_dvd_of_map_dvd (le_one_sub_inv_mul.exists_nsmul_mem_lattice_span e2 w d) map_polynomial_coefficients_2.1 _ (by
    obtain ⟨v, e⟩ := a3
    rw [sub_eq_iff_eq_add'.1 e, T, add_eq_zero_iff_eq_neg] at a1
    rw [a1, dvd_neg]; exact dvd_mul_right _ _)
  obtain ⟨V, π, hm, un, -, -, hV⟩ := (e1 p W m U w).2.2.2.2.1 c
  obtain ⟨c', hc'⟩ := un.exists_right_inv
  obtain ⟨v₀, wed_100⟩ := exists_analytic_auxiliary_set V.pad.2 (fun (v : Unit → V.S) _ => -c' * (π b + p * Q.eval₂ π (v ()))) fun k v v' z _ => by
    have := (mem_power_iff_dvd.1 (z ())).trans (sub_dvd_eval_sub _ _ (Q.map π))
    rw [eval_map, eval_map] at this
    rw [mem_power_iff_dvd, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact (mul_dvd_mul_left _ this).mul_left _
  refine ⟨c, V, π, π y + p ^ (a + r + 1) * v₀ (), c0, hm, ?_⟩
  rintro θ u ⟨evr_100, -, v, e⟩ - un
  obtain ⟨θ', rfl, -⟩ := hV _ θ map_polynomial_coefficients_2.2 un
  refine ⟨θ', rfl, ?_⟩
  rw [sub_eq_iff_eq_add'.1 e] at evr_100 ⊢
  rw [T, hb, map_mul, map_pow, map_natCast, ← mul_add, (map_polynomial_coefficients_2.1.pow _).left.mul_left_eq_zero_iff] at evr_100
  have blm_100 := congrArg θ' (congrFun wed_100 ())
  have def_100 := congrArg θ' hc'
  simp only [map_mul, map_add, map_neg, map_natCast, map_pow, hom_eval₂, map_one, RingHom.comp_apply] at evr_100 blm_100 def_100 un ⊢
  obtain ⟨s, hs⟩ := sub_dvd_eval_sub (θ' (v₀ ())) v (Q.map (θ'.comp π))
  rw [eval_map, eval_map] at hs
  have par_102 : IsUnit (θ' (π c) + p * s) := abs_val_eq_one_of_valuation_eq_one map_polynomial_coefficients_2.2 un ⟨-s, by ring⟩
  rw [sub_eq_zero.1 (par_102.mul_right_eq_zero.1 (show _ * (θ' (v₀ ()) - v) = 0 by
    linear_combination -evr_100 - p * hs - θ' (π c) * blm_100 - (θ' (π b) + p * eval₂ (θ'.comp π) (θ' (v₀ ())) Q) * def_100))]

include el ex e1 e2 w d in
theorem con_101 (N n : ℕ) (ih : ∀ V : RingExtensionWithParameters p W m, V.auxiliary_matrix_minor → ∀ P y, Num_100 V (ArithmeticProjectorData N P y (n + 1))) (P : U.S[X]) (y : U.S) :
    Num_100 U (ArithmeticProjectorData N P y n) := by
  have map_polynomial_coefficients_2 : comm_ring_condition p (BasePointFreeForms m W) := generic_point_degree_comparison w.2.1
  set Q := P.comp (C y + C ((p : U.S) ^ n) * X) with hQ
  have ev : ∀ (F : U.S[X]) (θ : U.S →+* BasePointFreeForms m W) v, (F.comp (C y + C ((p : U.S) ^ n) * X)).eval₂ θ v =
      F.eval₂ θ (θ y + p ^ n * v) := fun F θ v => by
    rw [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_pow, map_natCast]
  by_cases entry_condition : Q = 0
  · refine .homogeneous_ideal_linear_specialization d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) ?_
    rintro θ u ⟨-, a, v, e⟩ -
    have := congrArg (fun F => (derivative F).eval₂ θ v) entry_condition
    simp only [hQ, derivative_comp, derivative_add, derivative_C, derivative_C_mul_X, zero_add, eval₂_mul, eval₂_C, ev,
      derivative_zero, eval₂_zero] at this
    rw [map_pow, map_natCast, (map_polynomial_coefficients_2.1.pow _).left.mul_left_eq_zero_iff, ← sub_eq_iff_eq_add'.1 e] at this
    exact (a (this ▸ dvd_zero _)).elim
  obtain ⟨a, Q₁, h1, h2⟩ := exists_maximal_power_factor (π := C (p : U.S)) (x := Q) ((mem_of_ramification_not_dvd U.pad (leadingCoeff_ne_zero.2 entry_condition)).imp fun k h e =>
    h (by rw [← C_pow, C_dvd_iff_dvd_coeff] at e; exact e _))
  obtain ⟨k, _, _, _, q, hq⟩ := exists_residue_specialization w
  haveI := Fact.mk w.1
  haveI := (e1 p W m U w).1
  haveI : IsDomain (BasePointFreeForms m k) := NoZeroDivisors.to_isDomain _
  have ρ := hq.exists_etale_chart_auxiliary (m := m)
  have has_maximal_galois_displacement : Q₁.map (minpoly_eq_of_monic_irreducible p _) ≠ 0 := fun e => h2 ((C_dvd_iff_dvd_coeff _ _).2 fun i => (minimal_polynomial_reduction_compatible.2 _).1 (by
    rw [← coeff_map, e, coeff_zero]))
  refine .homogeneous_ideal_linear_specialization d (s := {I : Ideal (U.S ⧸ differential_lie_comparison_reindex p U.S)[X] | (I.IsPrime ∧ Q₁.map (minpoly_eq_of_monic_irreducible p _) ∈ I ∧ ∀ c, C c ∈ I → c = 0) ∧ ∃ G ∈ I, derivative G ∉ I})
    ((finite_primes_over_polynomial has_maximal_galois_displacement).subset fun I h => h.1) (fun I θ u => ArithmeticProjectorData N P y n θ u ∧ ∃ (v : _) (g : U.S ⧸ differential_lie_comparison_reindex p U.S →+* BasePointFreeForms m k), u = θ y + p ^ n * v ∧
      g.comp (minpoly_eq_of_monic_irreducible p _) = (MvPowerSeries.map q).comp θ ∧ ∀ r ∈ I, r.eval₂ g (MvPowerSeries.map q v) = 0) ?_ fun θ u r X => ?_
  · rintro I ⟨⟨_, -, ite_101⟩, G, ite_102, fou_104⟩
    obtain ⟨T, _, _, f, x, s, f1, s0, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_etale_domain ite_101 ite_102 fou_104
    obtain ⟨B, _, i, t, evr_100, blm_100, def_100, par_102⟩ := ex p _ T f U.pad.1 f1
    have ht : ReductionCompatible p t := ⟨blm_100, fun x => by rw [← RingHom.mem_ker, def_100, mem_span_singleton]⟩
    have exists_unique_adic_variable_lift : ring_hom_condition_1 p i := (etale_mod_prime_iff minimal_polynomial_reduction_compatible ht).2 ⟨f, f1, par_102.symm⟩
    obtain ⟨x, rfl⟩ := blm_100 x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine .pull w d (V := ext U i evr_100 exists_unique_adic_variable_lift) (π := i) ⟨rfl, fun _ => rfl⟩ (mt (minimal_polynomial_reduction_compatible.2 s).2 s0) (fun (b : B) exi_122 => ?_)
      (ih _ (show (differential_lie_comparison_reindex p B).IsPrime from def_100 ▸ RingHom.ker_isPrime t) (P.map i) (i y + (p : B) ^ n * x)) ?_
    · obtain ⟨a, a0, c, e⟩ := f2 _ (mt (ht.2 b).1 exi_122)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, rfl⟩ := blm_100 c
      exact ⟨a, c, mt (minimal_polynomial_reduction_compatible.2 a).2 a0, ht.eq.1 ((RingHom.congr_fun par_102 a).trans (e.trans (map_mul t _ _).symm))⟩
    · rintro θ _ ⟨⟨r1, r2, -⟩, v, g, rfl, g1, g2⟩ un
      obtain ⟨g', rfl, level_subgroup_of_matrix_and_polynomial⟩ := map_ring_bifiltration_exp_mul_exp _ g _ ((RingHom.congr_fun g1 s).symm ▸ un.map (MvPowerSeries.map q) :) g2
      obtain ⟨θ', t1, rfl⟩ := exists_compatible_ring_lift el w.1 evr_100 exists_unique_adic_variable_lift map_polynomial_coefficients_2.2 ρ θ (g'.comp t) (by rw [RingHom.comp_assoc, par_102]; exact g1)
      refine ⟨θ', rfl, (eval₂_map i θ' _).trans r1, fun e => r2 ?_, ?_⟩
      · rw [← eval₂_map, ← derivative_map]; exact e
      · show _ ∣ θ' (i y) + _ - θ' (i y + (p : B) ^ n * x)
        rw [map_add, map_mul, map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub, pow_succ]
        exact mul_dvd_mul_left _ (ρ.eq.1 (level_subgroup_of_matrix_and_polynomial.symm.trans (RingHom.congr_fun t1 x).symm))
  · obtain ⟨v, e⟩ := r.2.2
    rw [sub_eq_iff_eq_add'] at e
    obtain ⟨g, g1⟩ := (minimal_polynomial_reduction_compatible (p := p)).factorial_mem_prime_of_log_norm_bound ((MvPowerSeries.map q).comp θ) ρ.exists_bounded_local_ideal_expansion
    have z : (Q₁.map (minpoly_eq_of_monic_irreducible p _)).eval₂ g (MvPowerSeries.map q v) = 0 := by
      have := r.1
      rw [e, ← ev, ← hQ, h1, eval₂_mul, eval₂_pow, eval₂_C, map_natCast, (map_polynomial_coefficients_2.1.pow _).left.mul_left_eq_zero_iff] at this
      rw [eval₂_map, g1, ← hom_eval₂, this, map_zero]
    refine ⟨RingHom.ker (eval₂RingHom g (MvPowerSeries.map q v)), ⟨⟨RingHom.ker_isPrime _, z, fun c h => ?_⟩, ?_⟩,
      r, v, g, e, g1, fun _ h => h⟩
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (minimal_polynomial_reduction_compatible.2 c).2 (X.exists_nsmul_mem_lattice_span e2 w d c ((ρ.2 _).1 ((RingHom.congr_fun g1 c).symm.trans ((eval₂_C g (MvPowerSeries.map q v)).symm.trans h))))
    · obtain ⟨f, f1, f2⟩ := (etale_mod_prime_iff hq.cont_diff_and_polynomial_of_linear_generators minimal_polynomial_reduction_compatible).1 U.exists_unique_adic_variable_lift
      have map_ring_bifiltration_exp_mul_exp : ∀ x, g (f (MvPolynomial.map q x)) = MvPowerSeries.map q (θ (MvPolynomial.eval₂Hom U.j U.t x)) := fun x =>
        (congrArg g (RingHom.congr_fun f2 x)).trans (RingHom.congr_fun g1 _)
      obtain ⟨P₀, P0, hP⟩ := exists_polynomial_relation_over_base f1 g _ has_maximal_galois_displacement z
      obtain ⟨G, extend_with_witnesses, G2⟩ := polynomial_relation_of_specialization_1 (p := p) (MvPowerSeries.pderiv (R := k)) (fun i => g (f (.X i))) (fun i j => by
        rw [← MvPolynomial.map_X q, map_ring_bifiltration_exp_mul_exp, MvPolynomial.eval₂Hom_X', X.2.2, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
          map_add, MvPowerSeries.pderiv_C, zero_add, MvPowerSeries.pderiv_X, Pi.single_apply]
        simp only [eq_comm]) _ (g.comp f) (fun c => by
        obtain ⟨c, rfl⟩ := hq.1 c
        rw [RingHom.comp_apply, ← MvPolynomial.map_C q, map_ring_bifiltration_exp_mul_exp, MvPolynomial.eval₂Hom_C,
          show θ (U.j c) = MvPowerSeries.C c from RingHom.congr_fun X.1 c, MvPowerSeries.map_C]; rfl) (fun _ => rfl) P0 hP
      exact ⟨G.map f, (eval₂_map f g _).trans extend_with_witnesses, fun h => G2 (by rw [← eval₂_map, ← derivative_map]; exact h)⟩

include el ex e1 e2 in
theorem exists_bounded_specializations : projective_box_power_comparison := fun p W _ m U w d P P0 => by
  have map_polynomial_coefficients_2 : comm_ring_condition p (BasePointFreeForms m W) := generic_point_degree_comparison w.2.1
  have all : ∀ N j n, n + j = N → ∀ V : RingExtensionWithParameters p W m, V.auxiliary_matrix_minor → ∀ P y, Num_100 V (ArithmeticProjectorData N P y n) := fun N j => by
    induction j with
    | zero => rintro n rfl V d; exact exists_valuation_adapted_coordinates e1 e2 w d n
    | succ j ih => exact fun n e V d => con_101 el ex e1 e2 w d N n (ih (n + 1) (by omega))
  haveI := prime_quotient_substitution_relations U.pad d
  haveI := prime_quotient_substitution_relations w.2.1 w.2.2.1.isPrime
  haveI : IsDomain (BasePointFreeForms m W) := NoZeroDivisors.to_isDomain _
  haveI := (e1 p W m U w).1
  haveI : CharZero U.S := charZero_of_inj_zero fun n hn => by_contra fun n0 => by
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p, Nat.cast_mul, Nat.cast_pow, (U.pad.1.pow _).left.mul_left_eq_zero_iff] at hn
    have := (Nat.coprime_ordCompl w.1 n0).cast (R := U.S)
    rw [hn, isCoprime_zero_right] at this
    exact prime_not_dvd_one d this.dvd
  obtain ⟨h, V, π, y, a, b, c⟩ : Num_100 U fun θ u => P.eval₂ θ u = 0 := by
    refine .homogeneous_ideal_linear_specialization d (finite_primes_over_polynomial P0) (fun I θ u => ∀ r ∈ I, r.eval₂ θ u = 0) ?_ fun θ u r X =>
      ⟨RingHom.ker (eval₂RingHom θ u), ⟨RingHom.ker_isPrime _, r, fun c h => eq_zero_of_forall_pow_dvd U.pad.2 fun k => mem_power_iff_dvd.2
        (prime_pow_dvd_of_map_dvd (X.exists_nsmul_mem_lattice_span e2 w d) map_polynomial_coefficients_2.1 k (by rw [(eval₂_C θ u).symm.trans h]; exact dvd_zero _))⟩, fun _ h => h⟩
    rintro I ⟨_, ist_101, ite_101⟩
    obtain ⟨G, g1, g2⟩ := exists_transform_factorization ite_101 P0 ist_101
    obtain ⟨c, c0, b, e⟩ := dvd_nonzero_constant_in_quotient P0 ist_101 (mt Ideal.Quotient.eq_zero_iff_mem.1 g2)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq] at e
    obtain ⟨N, hN⟩ := mem_of_ramification_not_dvd U.pad c0
    refine .homogeneous_ideal_linear_specialization d (Set.finite_singleton ()) (fun _ => ArithmeticProjectorData N G 0 0) (fun _ _ => all N N 0 (zero_add N) U d G 0) fun θ u r X =>
      ⟨(), rfl, r G g1, fun h => hN (prime_pow_dvd_of_map_dvd (X.exists_nsmul_mem_lattice_span e2 w d) map_polynomial_coefficients_2.1 N ?_), by simp⟩
    have := r _ e
    rw [eval₂_sub, eval₂_C, eval₂_mul, sub_eq_zero] at this
    exact this ▸ h.mul_right _
  refine ⟨h, V, π, y, a, b, fun z _ un θ u e r => ?_⟩
  obtain rfl := e.2.1
  exact c θ u r e (MvPowerSeries.isUnit_iff_constantCoeff.2 un)

end finite_scale_index.period_coordinate_list.analytic_slice_decomposition
