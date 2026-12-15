import P.ThetaValueTable_M75688
import P.FiniteOrderSymmetricPhase_M75857
import P.ExistsAuxiliaryOfOrbitApproximation_M86282
import P.ExistsIntegralProjectiveFamily_M94629
import P.SumOverDeterminantFiber_M70795
import P.ExistsPolynomialRelationsOfIntegral_M24090

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Eff_100 MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : Alg_100 →+* ℂ}

def period_lattice_hom (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ V (Fin g) := .mk' exists_kernel_vector_or_bounded_multiplier weierstrass_p_add

noncomputable def quotient_invariant_family (h : Adj_101 Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : SeparatingFormFamily g k (V (Fin g) ⧸ L.map (period_lattice_hom g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  exi_130 := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (period_lattice_hom g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨EvenAutomorphicFunctionConditions Ω, h.integral_of_derivation_valuation_bounds, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.lattice_action_eq_sign_smul _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem Wei_100.eq_zero_of_torsion_vanishing_1 {F : V (Fin g) → ℂ} (hF : Wei_100 N Ω r F) (h : Adj_101 Ω) (hN : Even N) (M₀ : M ≠ 0)
    (hM : N * r ∣ M) (z : ∀ l : FiniteRelationWitnesses (Fin g) (N * M), F (torsion_card_le_degree_pow M (up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.adjoint_orbit_denominator_bound h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨s, hs⟩ := dist_le_of_rare_residue_error (m := N * M) l
  obtain ⟨q, hq⟩ := hs 0
  rw [show up (0 : FiniteRelationWitnesses (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have e : torsion_card_le_degree_pow M l = torsion_card_le_degree_pow M (up s) + (N : ℝ) • exists_kernel_vector_or_bounded_multiplier q := by
    rw [hq, torsion_card_le_degree_pow, torsion_card_le_degree_pow, weierstrass_p_add, period_pair_smul_1]
    push_cast
    match_scalars <;> field_simp
  exact mul_ne_zero (ex_pow_succ_ne_zero _) (e ▸ hl) ((congrFun (hF.period q) _).trans (z s))

theorem linear_independent_of_constants (h : Adj_101 Ω) (infinite_place_bounds_1 : κ ≠ 0) (alg : ∀ b, IsAlgebraic ℚ (theta_coefficient 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : FiniteRelationWitnesses (Fin g) N) : IsAlgebraic ℚ (exi_109 N Ω (torsion_card_le_degree_pow M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := normalized_generic_point_eq_exp h M₀ hM l b
  rw [q, mul_div_assoc, ← ex_int_mul]
  refine IsAlgebraic.mul (by simpa using algebraic_ex_rational (n * (1 / M ^ (2 : ℕ))))
    (algebraic_of_fourth_power_relations (α := FiniteRelationWitnesses (Fin g) 2) (y := fun s => theta_coefficient M Ω s / κ) (fun s => ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := theta_fourth_power_expansion h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (theta_constant Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (ex_pow_succ_ne_zero _)).2 (theta_coefficient_eq_phase_mul_constant h (t d)), mul_div_assoc]
    exact (algebraic_ex_rational _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (theta_coefficient M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace SeparatingFormFamily
variable {C : Type} [AddCommGroup C] {X : SeparatingFormFamily g k C ⊥}

theorem LatticeThetaFunction.form_transform_self {F : V (Fin g) → ℂ} (h : X.LatticeThetaFunction F) (σ) : X.mat_104 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := sym_integral_on_kernel e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.periodic_of_integral_pairing (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [sym_nsmul_right] at hz
  rw [sym_nsmul_left, sym_nsmul_right]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem exists_generic_torsion_point (infinite_place_bounds_1 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (theta_coefficient 8 X.Ω b / κ)) {w : FiniteRelationWitnesses (Fin g) (16 * k * M) → FiniteRelationWitnesses (Fin g) (16 * k) → Alg_100}
    (hw : ∀ l b, exi_109 (16 * k) X.Ω (torsion_card_le_degree_pow M (up l)) b = κ * e (w l b)) {v : Fin m → _ → Alg_100}
    (span : Submodule.span Alg_100 (Set.range v) =
      Submodule.span Alg_100 ((fun b l => w l b) '' {b | derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate b)})) :
    ∃ ψ : Fin m → V (Fin g) → ℂ, X.TranslationInvariantForms ψ ∧ (∀ i l, ψ i (torsion_card_le_degree_pow M (up l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.LatticeThetaFunction F) (h' : X.LatticeThetaFunction G) : X.LatticeThetaFunction (F + G) := ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.LatticeThetaFunction 0 := by simpa using (automorphic_norm_lattice_theta_function (X := X)).smul 0
  have value {b} (hb : derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate b)) (x) : X.base_estimate_of_norm_transform b x = exi_109 (16 * k) X.Ω x b := by
    rw [base_estimate_of_norm_transform, ite_eq_left hb, generic_point_eq_orbit_eval X.exi_130]
  have lift : ∀ u ∈ Submodule.span Alg_100 (Set.range v), ∃ F, X.LatticeThetaFunction F ∧ (∀ l, F (torsion_card_le_degree_pow M (up l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (base_estimate_is_theta_function b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ infinite_place_bounds_1]
      · obtain ⟨l, hl⟩ := X.integral _ (map_nsmul_zero_of_dvd hx (dvd_mul_left n M))
        obtain rfl : x = torsion_card_le_degree_pow (M * n) l := by
          rw [torsion_card_le_degree_pow, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact linear_independent_of_constants X.exi_130 infinite_place_bounds_1 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).form_transform_self σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate b)
  swap
  · rw [base_estimate_of_norm_transform, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun Alg_100).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (base_estimate_is_theta_function b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ => add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).weighted_frame_of_homogeneous_eval.eq_zero_of_torsion_vanishing_1 X.exi_130 (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum, mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem IntegralProjectiveFamily.torsion_relation_evaluation {ψ : Fin m → V (Fin g) → ℂ} {f Λ} (h : X.IntegralProjectiveFamily ψ f Λ) (s : X.TranslationInvariantForms ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * polynomial_level_bound g (16 * k) ∣ M) {v : Fin m → FiniteRelationWitnesses (Fin g) (16 * k * M) → Alg_100}
    (val : ∀ i l, ψ i (torsion_card_le_degree_pow M (up l)) = e (v i l)) {S : Set ((Fin (polynomial_level_bound g (16 * k)) → Fin m) → Alg_100)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span Alg_100 S) {y : Fin m → ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (polynomial_level_bound g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := Wei_100.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).weighted_frame_of_homogeneous_eval) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.eq_zero_of_torsion_vanishing_1 X.exi_130 (Even.mul_right (by decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.exists_auxiliary_of_orbit_approximation s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := plane_point_data.exists_fourier_family _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize polynomial_level_bound g (16 * k) = d at *
    refine ne ((finite_place_sum.K.obs_100.annihilator_condition_iff e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j, v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end SeparatingFormFamily

end NumberFieldEmbeddings_1
