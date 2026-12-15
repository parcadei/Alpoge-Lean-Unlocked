import P.AlgebraicRelationOfCofiniteSpecializat_M15755
import P.PolynomialExpressionBoundMapOfMonomial_M39928

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open Matrix finite_scale_index.L Filter Topology
open MvPolynomial hiding funext
open multivariate_polynomial_analytic_hypothesis (polynomial_ideal_point_set_condition)
open W (aeval_eq_zero_iff_of_prime_relation BoundedAlgebraicInteger bounded_complex_family)
open analytic_matrix_data.ProjectiveCoordinates (mapped_relation_iff_coeff_eq_zero)
variable {κ A : Type} {T : ℕ} {q : MvPolynomial κ ℤ}

def eval_weighted_scaling (T : ℕ) (q : MvPolynomial κ ℤ) (s : ℂ) (z : κ → ℂ) : ℂ :=
  ∑ m ∈ q.support, q.coeff m * (s ^ (T - ∑ i ∈ m.support, m i) * ∏ i ∈ m.support, z i ^ m i)
section
variable (d : q.totalDegree ≤ T)
include d
theorem coefficient_bound_of_algebraic_independence {m : κ →₀ ℕ} (h : m ∈ q.support) : T - ∑ i ∈ m.support, m i + ∑ i ∈ m.support, m i = T := by
  exact Nat.sub_add_cancel ((le_totalDegree h).trans d)
theorem eval_weighted_scaling_eq_pow_mul (s : ℂ) {z u : κ → ℂ} (e : ∀ i, z i = s * u i) : eval_weighted_scaling T q s z = s ^ T * aeval u q := by
  rw [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m h => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [← mul_assoc (s ^ _), ← pow_add, coefficient_bound_of_algebraic_independence d h, mul_left_comm]
theorem eval_weighted_scaling_mem_filtration {𝓕 : ℕ → Set (A → ℂ)} (G : GradedFractionGenerators 𝓕) {w : ℕ} {s : A → ℂ} {z : A → κ → ℂ} (a : s ∈ 𝓕 w) (b : ∀ i, (z · i) ∈ 𝓕 w) :
    (fun y => eval_weighted_scaling T q (s y) (z y)) ∈ 𝓕 (w * T) := by
  exact differential_independence_3.exists_simultaneous_valuation_witness G _ _ fun m h => differential_independence_3.mul G (differential_independence_3.exists_uniform_valuation_bound_of_is_algebraic G a _) (differential_independence_3.witt_filtration_finset_prod G _ fun i _ => differential_independence_3.exists_uniform_valuation_bound_of_is_algebraic G (b i) (m i)) (by
    rw [← Finset.mul_sum, ← mul_add, coefficient_bound_of_algebraic_independence d h])
theorem bounded_algebraic_integer_eval_weighted_scaling [Fintype κ] (c : ∀ m, |q.coeff m| ≤ T) {b : ℝ} {s : ℂ} {z : κ → ℂ} (a : BoundedAlgebraicInteger b s) (a' : ∀ i, BoundedAlgebraicInteger b (z i)) :
    BoundedAlgebraicInteger (((T + 1) ^ Fintype.card κ * T : ℕ) + T * b) (eval_weighted_scaling T q s z) := by
  classical
  refine W.IntegralLinearIndependence.polynomial_expression_bound_map_of_monomials _ _ _ (fun m h => W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.mul (W.IntegralLinearIndependence.pow a _) (W.IntegralLinearIndependence.witt_filtration_finset_prod _ _ _ fun i _ => W.IntegralLinearIndependence.pow (a' i) (m i)))
    (by rw [← Finset.sum_mul, ← Nat.cast_sum, ← add_mul, ← Nat.cast_add, coefficient_bound_of_algebraic_independence d h])) (le_trans ?_
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  refine (Finset.sum_le_card_nsmul _ _ (T : ℝ) fun m _ => by exact_mod_cast c m).trans ?_
  rw [nsmul_eq_mul, ← Nat.cast_mul]
  exact Nat.cast_le.2 (Nat.mul_le_mul_right _ ((Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (T + 1))
    (fun m i => m i) (fun m h => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((monomial_le_degreeOf i h).trans ((degreeOf_le_totalDegree q i).trans d)))) DFunLike.coe_injective.injOn).trans_eq (by simp)))
end
theorem mk {e k : ℕ} {v : (Fin e → Fin (k + 1)) → ℂ} (v0 : v ≠ 0) : ∃ P : MvPolynomial (Fin e) ℂ, P ≠ 0 ∧ P.totalDegree ≤ e * k ∧
    (∀ m, P.coeff m = 0 ∨ ∃ μ, P.coeff m = v μ) ∧ ∀ u, eval u P = ∑ μ, v μ * ∏ i, u i ^ (μ i : ℕ) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : (Fin e → Fin (k + 1)) → Fin e →₀ ℕ, ∀ μ i, j μ i = μ i :=
    ⟨fun μ => Finsupp.equivFunOnFinite.symm fun i => μ i, fun _ _ => rfl⟩
  have c : ∀ μ, (∑ ν, monomial (j ν) (v ν)).coeff (j μ) = v μ := fun μ => by
    rw [coeff_sum, Fintype.sum_eq_single μ fun ν n => (coeff_monomial _ _ _).trans (if_neg fun t => n (funext fun i =>
      Fin.ext (by rw [← hj, t, hj]))), coeff_monomial, if_pos rfl]
  refine ⟨∑ ν, monomial (j ν) (v ν), fun z => v0 (funext fun μ => by rw [← c, z]; rfl), totalDegree_finsetSum_le fun ν _ =>
    (totalDegree_monomial_le _ _).trans ?_, fun m => (em (m ∈ Set.range j)).symm.imp (fun n => ?_) ?_, fun u => ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (Finset.sum_le_card_nsmul _ _ k fun i _ => (hj ν i).trans_le (ν i).is_le).trans_eq (by simp)
  · exact (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun ν _ => (coeff_monomial _ _ _).trans (if_neg fun t => n ⟨ν, t⟩))
  · rintro ⟨μ, rfl⟩; exact ⟨μ, c μ⟩
  · simp only [map_sum, eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, hj]
theorem exists_quartic_duplication_matrix (tendsto_coeff_sum_smul : field_restriction_condition) (hz : W.galois_label_integrality_condition) (e r w w' : ℕ) : ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (𝓕 : ℕ → Set (A → ℂ)) (Z Ξ : Set A)
    (π : A → Fin (e + 1) → ℂ) (s : A → ℂ) (z u : A → κ → ℂ) (q : Fin (e + 1) → MvPolynomial κ ℤ) (T b : ℕ), Fintype.card κ = r → GradedFractionGenerators 𝓕 →
    function_family_on_set 𝓕 Z → ideal_tuple_condition 𝓕 Z e T → 0 < w' → (∀ i, (π · i) ∈ 𝓕 w') → s ∈ 𝓕 w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ y, s y ≠ 0 → ∀ i, z y i = s y * u y i) →
    (∀ i, (q i).totalDegree ≤ T ∧ ∀ m, |(q i).coeff m| ≤ T) → complex_coordinate_family_condition_on Z π → Ξ ⊆ Z → (∀ j ≤ (T + 2) ^ c, ∀ Φ : MvPolynomial _ ℂ,
      Φ.IsHomogeneous j → (∀ y ∈ Ξ, eval (π y) Φ = 0) → Φ = 0) →
    (∀ y ∈ Ξ, s y ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧ BoundedAlgebraicInteger b t ∧ ∀ i, BoundedAlgebraicInteger b (t * u y i)) → ∃ P : MvPolynomial (Fin (e + 1)) ℂ, P ≠ 0 ∧
      P.totalDegree ≤ (T + 2) ^ c ∧ (∀ m, BoundedAlgebraicInteger ((T + b + 2) ^ c : ℕ) (P.coeff m)) ∧ ∀ y ∈ Z, s y ≠ 0 → eval (fun i => aeval (u y) (q i)) P = 0 := by
  obtain ⟨c1, tendsto_coeff_sum_smul⟩ := tendsto_coeff_sum_smul e
  obtain ⟨K, hK, is_regular_prime_cast⟩ : ∃ K : ℕ → ℕ, (∀ T, K T = T * (w + (e + 1) * (w * T) + 1) ^ e) ∧ weighted_norm_bound K := ⟨_, fun _ => rfl, by
    repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow⟩
  obtain ⟨c, hc⟩ := weighted_norm_bound.le (f := fun T => (w' + (w + (e + 1) * (w * T * K T)) + T + 2) ^ c1 + (e + 1) * K T +
    (K T + 1) ^ (e + 1) * ((e + 1) * (K T * ((T + 1) ^ r * T + T * T)) + (K T + 1) ^ (e + 1)))
    (by repeat' first | exact is_regular_prime_cast | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow)
  replace hc := fun T : ℕ => Nat.cast_le.1 ((hc T T T.cast_nonneg (le_add_of_nonneg_right zero_le_one)).trans_eq
    (by norm_cast : _ = (((T + 2) ^ c : ℕ) : ℝ)))
  refine ⟨c, fun A κ _ 𝓕 Z Ξ π s z u q T b cr G ir dg adjoint_relation_of_local_coordinates p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound ind sub operator_family_lipschitz_bound cont_diff_at_smul_fderiv_apply => ?_⟩
  subst cr
  have hk := hK T
  have km : K T ≤ K (T + b) := by rw [hK, hK]; have := Nat.le_add_right T b; gcongr
  have h1 := hc T
  have h2 := le_add_self.trans (hc (T + b))
  generalize K T = k at hk km h1
  let R := fun (μ : Fin (e + 1) → Fin (k + 1)) (s : ℂ) (z : κ → ℂ) => ∏ i, eval_weighted_scaling T (q i) s z ^ (μ i : ℕ) * (s ^ T) ^ (k - μ i)
  have r1 : ∀ (v : _ → ℂ) s (z u : κ → ℂ), s ≠ 0 → (∀ i, z i = s * u i) →
      (∑ μ, v μ * R μ s z = 0 ↔ ∑ μ, v μ * ∏ i, aeval u (q i) ^ (μ i : ℕ) = 0) := fun v s z u s0 a => by
    have : ∀ μ, R μ s z = (∏ _ : Fin (e + 1), (s ^ T) ^ k) * ∏ i, aeval u (q i) ^ (μ i : ℕ) := fun μ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [eval_weighted_scaling_eq_pow_mul (closed_pair_orbit_bound i).1 s a, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (μ i).is_le]
    simp only [this, mul_left_comm (v _), ← Finset.mul_sum]
    exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (pow_ne_zero _ s0))
  have r2 : ∀ μ, (fun y => s y * R μ (s y) (z y)) ∈ 𝓕 (w + (e + 1) * (w * T * k)) := fun μ =>
    differential_independence_3.mul G p2 (differential_independence_3.witt_filtration_finset_prod G Finset.univ (w := fun _ => w * T * k) fun i _ => differential_independence_3.mul G (differential_independence_3.exists_uniform_valuation_bound_of_is_algebraic G (eval_weighted_scaling_mem_filtration (closed_pair_orbit_bound i).1 G p2 projection_eq_of_bracket_eq_zero) _)
      (differential_independence_3.exists_uniform_valuation_bound_of_is_algebraic G (differential_independence_3.exists_uniform_valuation_bound_of_is_algebraic G p2 T) _) (by rw [← mul_add, Nat.add_sub_cancel' (μ i).is_le])) (by simp)
  have add_le_mul_add_div : ∀ (v : _ → ℂ) y, ∑ μ, v μ * (s y * R μ (s y) (z y)) = 0 ↔ (s y ≠ 0 → ∑ μ, v μ * ∏ i, aeval (u y) (q i) ^ (μ i : ℕ) = 0) :=
    fun v y => by
      simp only [mul_left_comm (v _), ← Finset.mul_sum, mul_eq_zero, or_iff_not_imp_left]
      exact forall_congr' fun n => r1 v _ _ _ n (transpose_mul_form_eq_form_mul y n)
  obtain ⟨a, a0, a1⟩ := differential_independence_3.exists_nontrivial_simultaneous_relation (dg _) (fun (_ : Unit) μ => _) (fun _ => r2) (by
    rw [Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ']
    refine ((Nat.mul_le_mul_left T (Nat.pow_le_pow_left (m := (w + (e + 1) * (w * T) + 1) * (k + 1)) (by
      nlinarith [Nat.zero_le (w * k), Nat.zero_le ((e + 1) * (w * T))]) e)).trans_eq (by rw [mul_pow, ← mul_assoc, ← hk])).trans_lt
        (Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  choose t t0 t1 t2 using fun y : {y ∈ Ξ | s y ≠ 0} => cont_diff_at_smul_fderiv_apply y y.2.1 y.2.2
  obtain ⟨μ, n⟩ := Function.ne_iff.1 a0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := W.IntegralLinearIndependence.exists_independent_subfamily_span_eq (hz _ _ (fun y μ => R μ (t y) fun i => t y * u y i) ((e + 1) * (k * ((T + 1) ^ Fintype.card κ *
    T + T * b)) : ℕ) ((k + 1) ^ (e + 1)) (Nat.cast_nonneg _) (fun y μ => W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.witt_filtration_finset_prod _ _ _ fun i _ => W.IntegralLinearIndependence.mul
      (W.IntegralLinearIndependence.pow (bounded_algebraic_integer_eval_weighted_scaling (closed_pair_orbit_bound i).1 (closed_pair_orbit_bound i).2 (t1 y) (t2 y)) _) (W.IntegralLinearIndependence.pow (W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.pow (t1 y) T) (le_add_of_nonneg_left
        (Nat.cast_nonneg ((T + 1) ^ Fintype.card κ * T)))) _)) (by
      simp only [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (μ _).is_le]
      simp)) ((Submodule.finrank_le _).trans_eq (by simp)) a fun y => (dotProduct_comm _ _).trans
        ((r1 a _ _ _ (t0 y) fun _ => rfl).2 ((add_le_mul_add_div a y).1 (a1 () y (sub y.2.1)) y.2.2))) n
  obtain ⟨P, evr_100, blm_100, def_100, par_102⟩ := mk (Function.ne_iff.2 ⟨μ, v0⟩)
  refine ⟨P, evr_100, blm_100.trans (le_trans (by omega) h1), fun m => (def_100 m).elim (fun e => e ▸ W.IntegralLinearIndependence.exists_bounded_local_ideal_expansion) fun ⟨ν, e⟩ => e ▸ W.IntegralLinearIndependence.mono (v2 ν)
    (by
      refine le_trans ?_ (Nat.cast_le.2 h2)
      have := Nat.le_add_right T b
      have := Nat.le_add_left b T
      norm_cast
      gcongr), fun y m => (par_102 _).symm ▸ (add_le_mul_add_div v y).1 (by_contra fun n => ?_)⟩
  obtain ⟨j, Φ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation⟩ := tendsto_coeff_sum_smul A 𝓕 Z π _ w' _ T G ir dg adjoint_relation_of_local_coordinates p1 ind (differential_independence_3.exists_simultaneous_valuation_witness G Finset.univ v fun μ _ => r2 μ) ⟨y, m, n⟩
  exact c2 (operator_family_lipschitz_bound j (c1.trans (le_trans (by omega) h1)) Φ curve_point_vanishing_of_fiber_hypotheses fun x o => integer_ring_criterion_of_saturation x (sub o) ((add_le_mul_add_div v x).2 fun n =>
    (r1 v _ _ _ (t0 ⟨x, o, n⟩) fun _ => rfl).1 ((dotProduct_comm _ _).trans (v1 ⟨x, o, n⟩))))

theorem ana_100 (c : ℕ → ℕ) (n : ℕ) : ∃ C, ∀ e ≤ n, ∀ x, (x + 2) ^ c e ≤ (x + 2) ^ C := by
  exact ⟨(Finset.range (n + 1)).sup c, fun e h x => Nat.pow_le_pow_right (by omega)
    (Finset.le_sup (f := c) (Finset.mem_range.2 (by omega)))⟩
theorem linear_differential_operator_identity (d B : ℕ) {η : ℝ} (h : 0 ≤ η) : ∃ T : ℕ, d + η + B ≤ T ∧ T ≤ d + η + B + 1 ∧ d + B ≤ T := by
  refine ⟨d + ⌈η⌉₊ + B, ?_, ?_, by omega⟩ <;> push_cast <;> linarith [Nat.le_ceil η, Nat.ceil_lt_add_one h]
theorem valuation_polynomial_of_nondegeneracy (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (S : DerivationEmbeddingInvariance) : valuation_polynomial_condition S := by
  intro mul_le_small_rpow tendsto_coeff_sum_smul hk hz exists_valuation_comparison_family D cr
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨G, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_valuation_comparison_family D
  obtain ⟨w, -, ⟨-, wei_121, h_loc_2231⟩, -⟩ := f2 3 _ _ _ b
  choose cc hc using fun e => exists_quartic_duplication_matrix tendsto_coeff_sum_smul hz e (Fintype.card (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3))) (w + w) w
  obtain ⟨C, hC⟩ := ana_100 cc D.n
  obtain ⟨c2, mul_le_small_rpow⟩ := mul_le_small_rpow D
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hk⟩ := hk D cr
  obtain ⟨c, he⟩ := weighted_norm_bound.le (f := fun T => (T + 2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ curve_point_vanishing_of_fiber_hypotheses + 2) ^ C)
    (by repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow)
  refine ⟨c, fun y k η V δ B B' N d i₀ i₁ q integrable_fderiv_smul ho o de hm exi_145 dl le hq => ?_⟩
  obtain ⟨I, mul_le_small_rpow⟩ := mul_le_small_rpow y k η V B' integrable_fderiv_smul ho o de
  replace hk := fun α N => hk y o.1 η α N ho.1 ⟨b.model.ne y o.1, ho.2.imp fun s a => ⟨a.1, fun i => (a.2 i).2⟩⟩
  have eta_pos := ho.1
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := linear_differential_operator_identity (Module.finrank ℚ k) B eta_pos
  replace he := he T _ (by positivity) t2
  replace hC := hC _ (sandwiched_adjoint_mem (U := V) (x := y))
  have iso := ideal_bound_of_field_conditions hm exi_145
  have bounded_relation_complexity_of_section_coordinate := mapped_relation_iff_coeff_eq_zero.1 iso
  have g1 : ∀ i, ((S.C D).θ 3 · i) ∈ exists_local_analytic_test D (D.norm_kronecker_eq_mul (3 * N ^ 2)) w := fun i =>
    ⟨(h_loc_2231 i).1, fun γ a => (h_loc_2231 i).2 γ (lo (dvd_mul_right _ _) a)⟩
  have g2 := fun i => map_ring_bifiltration_exp_mul_exp δ _ _ w _ iso (lo (one_dvd _)) (lo (one_dvd _)) (fun γ => affine_relation_arithmetic_action cn lv iso exi_145) (h_loc_2231 i)
  generalize (S.C D).θ 3 = θ at mul_le_small_rpow hk g1 g2 ⊢
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := hc _ _ _ (exists_local_analytic_test D (D.norm_kronecker_eq_mul (3 * N ^ 2))) (D.analytic_sequence_of_auxiliary_hypotheses V y) {x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y | ∃ α N', D.Hom D α ∧ polynomial_ideal_point_set_condition N' α ∧
      Real.log N' ≤ ((T + (T + 2) ^ C + 2) ^ c2 : ℕ) ∧ x = aeval_eq_zero_iff_of_prime_relation α y} (fun x => θ x ∘ I) _
    (fun x => Sum.elim (fun i => θ x i * (θ (aeval_eq_zero_iff_of_prime_relation δ x) i₁ / D.automorphy_factor_pow_ne_zero_and_continuous (polynomial_differentiation_condition_1.com_124 δ) x ^ w)) fun i => θ x i₀ * (θ (aeval_eq_zero_iff_of_prime_relation δ x) i / D.automorphy_factor_pow_ne_zero_and_continuous (polynomial_differentiation_condition_1.com_124 δ) x ^ w))
    (fun x => Sum.elim (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i₀ x) (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ i₁ (aeval_eq_zero_iff_of_prime_relation δ x))) q T (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ curve_point_vanishing_of_fiber_hypotheses) rfl (G _)
    ⟨⟨y, o.1, (sub_self y).symm ▸ zero_mem _⟩, fun _ _ f a g a' => (count_le_succ_height_mul_pi D V y o).2.2.2.2.2.2.2.1 f g a.1.1 a'.1.1⟩
    (bounded_transcendence_mono dl dvd_rfl (by omega)) wei_121 (fun i => g1 _) (differential_independence_3.mul (G _) (g1 i₀) (g2 i₁) rfl)
    (Sum.forall.2 ⟨fun i => differential_independence_3.mul (G _) (g1 i) (g2 i₁) rfl, fun i => differential_independence_3.mul (G _) (g1 i₀) (g2 i) rfl⟩) (fun x n => by
      have n1 := left_ne_zero_of_mul n
      have power_growth_estimate_of_le_pow := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, SiegelGeometry.F.exists_intermediate_field_with_indep_generators] <;> field_simp)
    (fun i => ⟨(hq i).1.trans (by omega), fun m => ((hq i).2 m).trans (by omega)⟩)
    (fun j Φ a z => mul_le_small_rpow j Φ a fun α _ _ _ _ m => z _ m) (Set.sep_subset _ _) (fun j l Φ a z => mul_le_small_rpow j Φ a fun α N' u v s m =>
      z _ ⟨m, α, N', u, v, s.trans (by
        have : (B' : ℝ) ≤ B := Nat.cast_le.2 (by omega)
        have : (j : ℝ) ≤ _ := Nat.cast_le.2 (l.trans (hC T))
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _), rfl⟩) (by
      rintro _ ⟨m, α, N', u, v, s, rfl⟩ n
      have n1 := left_ne_zero_of_mul n
      have power_growth_estimate_of_le_pow := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      obtain ⟨-, s1, a0, a1⟩ := hk α N' u v
      obtain ⟨-, s2, exi_122, evr_100⟩ := hk (δ * α) (N * N') (mapped_relation_iff_coeff_eq_zero.2 (matrix_transform_mul_1 δ α ▸ analytic_on_complex_ball.G.differential_height_family_condition.mul bounded_relation_complexity_of_section_coordinate (mapped_relation_iff_coeff_eq_zero.1 (ideal_bound_of_field_conditions u v)))).2.2 (by
        obtain ⟨x0, x1, A, B, a, b⟩ := exi_145
        obtain ⟨frame_residual, mixed_anticommutator_eq_scaled_delta, A', B', a', b'⟩ := v
        have z : ∀ A B : transform_compatible D.n ℤ, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (A * B) = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
        exact ⟨Nat.mul_pos x0 frame_residual, det_mul δ α ▸ mul_ne_zero x1 mixed_anticommutator_eq_scaled_delta, A * A', B' * B,
          by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul],
          by rw [z, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩)
      rw [show aeval_eq_zero_iff_of_prime_relation (δ * α) y = aeval_eq_zero_iff_of_prime_relation δ (aeval_eq_zero_iff_of_prime_relation α y) from (congrArg (· *ᵥ y) (matrix_transform_mul_1 δ α)).trans (mulVec_mulVec _ _ _).symm, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.2 exi_145.1.ne') (Nat.cast_ne_zero.2 v.1.ne')] at evr_100
      have k := fun i j => W.IntegralLinearIndependence.mono (B' := (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ curve_point_vanishing_of_fiber_hypotheses : ℕ)) (W.IntegralLinearIndependence.mul (a1 i) (evr_100 j)) (by
        have := Real.log_natCast_nonneg N
        have := Real.log_natCast_nonneg N'
        have := (Real.log_le_self N.cast_nonneg).trans (Nat.cast_le.2 (by omega : N ≤ T))
        have : η ≤ T := le_trans (by linarith [(Module.finrank ℚ k).cast_nonneg (α := ℝ), B.cast_nonneg (α := ℝ)]) t1
        generalize (T + (T + 2) ^ C + 2) ^ c2 = Λ at s
        push_cast
        rw [two_mul]
        exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _))
      refine ⟨_, mul_ne_zero (mul_ne_zero a0 n1) (mul_ne_zero exi_122 power_growth_estimate_of_le_pow), k i₀ i₁, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
      · convert k i i₁ using 1
        simp only [Sum.elim_inl, SiegelGeometry.F.exists_intermediate_field_with_indep_generators]; field_simp
      · convert k i₀ i using 1
        simp only [Sum.elim_inr, SiegelGeometry.F.exists_intermediate_field_with_indep_generators]; field_simp)
  exact ⟨P, p1, (Nat.cast_le.2 (p2.trans ((hC T).trans (Nat.pow_le_pow_left (by omega) C)))).trans he,
    fun m => W.IntegralLinearIndependence.mono (projection_eq_of_bracket_eq_zero m) ((Nat.cast_le.2 (hC _)).trans he), fun x m n n' => transpose_mul_form_eq_form_mul x m (mul_ne_zero n (div_ne_zero n'
      (pow_ne_zero _ (complex_matrix_eq_map_real_1 δ ▸ (analytic_matrix_data.K.automorphy_factor_action cn bounded_relation_complexity_of_section_coordinate m.1).1))))⟩

theorem exists_bounded_compatible_level (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (cont_diff_at_smul_fderiv_apply : fib_100.stabilizer_lift_compatibility) (D : IsHypersurfacePresentation) : ∃ f, weighted_norm_bound f ∧ ∀ U y (B T : ℕ),
    D.lie_subspace_compatible U y → D.subalgebra_compatibility U B → B ≤ T → ∃ N ≤ f T, D.subalgebra_compatibility (D.exists_common_valuation_denominator U) N := by
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C separating_coordinates_smul using fun P => fib_100.InvariantSubmodule.exists_quadratic_lattice_bound (D := D) separating_coordinates_smul P c0
  obtain ⟨a, ha⟩ := cont_diff_at_smul_fderiv_apply D
  refine ⟨fun T => ((PP.sup C * T ^ 2 + 2) ^ a + 2) ^ a, by
    repeat' first | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow, fun U y B T o de le => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1
  refine ((ha (D.exists_common_valuation_denominator _) _ ((ha _ _ (fib_100.bounded_integral_flat_relation.mono (separating_coordinates_smul P _ _ B hr o' (local_approximation_bound.matrix_condition_map g de)).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left le 2)))).2 ⊥ (show (⊥ : RootCorootAxioms D.n) ≤ _ from bot_le)).2).1 _ (count_le_succ_height_mul_pi D _ _ o').2.2.2.1).imp fun N h => ⟨h.1, ?_⟩
  have := local_approximation_bound.matrix_condition_map (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level (inv_mem hγ)) h.2
  rwa [← valuation_compatible_homogeneous g, ← Submodule.map_comp, ← mulVecLin_mul, show inv_height_bound_iff_mul_mem γ⁻¹ * inv_height_bound_iff_mul_mem γ = 1 from (lift_mul_inv_and_inv_mul γ).2, mulVecLin_one,
    Submodule.map_id] at this
theorem polynomial_derivative_of_theta_relations (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (re : valuation_reduction_principle) (separating_coordinates_smul : unlikely_intersection_height_bound) (cont_diff_at_smul_fderiv_apply : fib_100.stabilizer_lift_compatibility) (ho : RationalBoxApproximation.analytic_differential_condition_7) (S : DerivationEmbeddingInvariance) :
    polynomial_differential_hypothesis S := by
  classical
  intro dg el sl exists_unique_adic_variable_lift lo hs total_degree_aeval_le_sq D cr
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨f, pf, bounded_polynomial_projection⟩ := exists_bounded_compatible_level lv count_le_succ_height_mul_pi lie_compatible_arithmetic_action re separating_coordinates_smul cont_diff_at_smul_fderiv_apply D
  obtain ⟨c1, dg⟩ := dg D cr
  obtain ⟨c2, el⟩ := el D
  obtain ⟨integer_ring_criterion_of_saturation, sl⟩ := sl D cr
  choose cc lo using lo
  obtain ⟨curve_point_bound_of_auxiliary_bounds, hC⟩ := ana_100 cc D.n
  obtain ⟨valuation_extension_of_approximation, total_degree_aeval_le_sq⟩ := total_degree_aeval_le_sq D
  obtain ⟨polynomial_reduction_of_finite_count, hs⟩ := hs ((S.C D).r 3)
  obtain ⟨β, hβ, pβ⟩ : ∃ β : ℕ → ℕ, (∀ T, β T = f T + (T + 2) ^ c2 + (T + 3 * ((T + 2) ^ c2) ^ 2 + 2) ^ c1 + 2) ∧ weighted_norm_bound β :=
    ⟨_, fun _ => rfl, by repeat' first | exact pf | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow⟩
  obtain ⟨c, he⟩ := weighted_norm_bound.le (f := fun T => (T + 2) ^ valuation_extension_of_approximation + 2 * ((T + 2) ^ valuation_extension_of_approximation + ((T + β T + 2) ^ integer_ring_criterion_of_saturation + ((T + β T + 2) ^ integer_ring_criterion_of_saturation + 2) ^ curve_point_bound_of_auxiliary_bounds) + 2) ^ polynomial_reduction_of_finite_count)
    (by repeat' first | exact pβ | exact .analytic_at_matrix_of | exact .algebraic_relation_of_cofinite_specializations _ | apply weighted_norm_bound.add | apply weighted_norm_bound.mul | apply weighted_norm_bound.pow)
  refine ⟨c, fun y k η U t x B integrable_fderiv_smul hh inu_100 de bifiltration_and_deriv_compatibility_of_over m p hB => ?_⟩
  have eta_pos := hh.1
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := linear_differential_operator_identity (Module.finrank ℚ k) B eta_pos
  replace he := he T _ (by positivity) t2
  have evaluate_at : B ≤ T := by omega
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := total_degree_aeval_le_sq y k U t x B integrable_fderiv_smul inu_100 de m p hB
  replace mul_106 := mul_106.trans (Nat.pow_le_pow_left (Nat.add_le_add_right matrix_submodule_bound_combined 2) valuation_extension_of_approximation)
  obtain ⟨B', evr_100, blm_100⟩ := bounded_polynomial_projection U y B T inu_100.1 de evaluate_at
  obtain ⟨δ, N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := (el x m.1 t B (fib_100.InvariantSubmodule.exists_bounded_annihilating_polynomials p)).2 hB
  replace n1 := n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right evaluate_at 2) c2)
  have option_equiv_left_rename_some := (count_le_succ_height_mul_pi D U y inu_100.1).2.2.2.1
  obtain ⟨h_loc_3758, e⟩ := (polynomial_continuity_2 D _ y option_equiv_left_rename_some).1 x m
  have iso := ideal_bound_of_field_conditions power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power
  have fx := eval_algebra_map_commutes (fun b => (mixed_sum_le_cube b).2) (fib_100.InvariantSubmodule.exists_bounded_annihilating_polynomials p)
  obtain ⟨i₀, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne x m.1)
  have := exists_unique_adic_variable_lift D 3 _ _ _ three_pos dvd_rfl b _ x δ i₀ h_loc_3758 iso fx (Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 (by
      refine Algebra.adjoin_induction (p := fun a _ => ∀ v ∈ D.exists_common_valuation_denominator U, a *ᵥ v ∈ D.exists_common_valuation_denominator U) (by rintro _ rfl; exact option_equiv_left_rename_some.2.1 _ p.1)
        (fun r v a => ?_) (fun _ _ _ _ a a' v s => by rw [add_mulVec]; exact add_mem (a v s) (a' v s))
        (fun _ _ _ _ a a' v s => by rw [← mulVec_mulVec]; exact a _ (a' v s)) eight_mul_sq_le_add_three_cube
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ a)) (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2
        ((isUnit_iff_isUnit_det _).2 polynomial_bound_by_sixth_power.2.1.isUnit)) _).finrank_eq.le)
    (fun a s z => p.2 a s (by rw [ad_mul_vec_eq_neg_swap, (mixed_sum_le_cube a).1 z, neg_zero])) n
  rw [e, chart_fiber_eq m] at this
  obtain ⟨I, hI⟩ := this
  have matrix_reduction_of_auxiliary_bounds : ∀ i, Tendsto ((S.C D).θ 3 · i) (𝓝[D.X] x) _ := fun i => ((ho D).2.1 _ (b.integral_of_derivation_valuation_bounds i).1).1 x m.1
  have le : 𝓝[D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y] x ≤ 𝓝[D.X] x := nhdsWithin_mono _ (Set.sep_subset _ _)
  have h_loc_17617 : Tendsto (aeval_eq_zero_iff_of_prime_relation δ) (𝓝[D.X] x) (𝓝[D.X] (aeval_eq_zero_iff_of_prime_relation δ x)) :=
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin power_growth_estimate_of_le_pow.2
  rw [fx] at h_loc_17617
  have x1 : ∀ i μ, |(X i : MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ).coeff μ| ≤ 1 := fun i μ => by
    rw [X, coeff_monomial]; split_ifs <;> simp
  have h_le_977 : 2 ≤ β T := hβ T ▸ le_add_self
  obtain ⟨s, s0, s1, s2⟩ := hs k' (SiegelGeometry.F.exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₀ x) ((T + β T + 2) ^ integer_ring_criterion_of_saturation + ((T + β T + 2) ^ integer_ring_criterion_of_saturation + 2) ^ curve_point_bound_of_auxiliary_bounds : ℕ) ad_mul_vec_eq_inclusion_mul_ad_mul_projection.2.1
    (Nat.cast_nonneg _) fun j => ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection.2.2.2 j i₀, by
      obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := sl y k η _ δ (β T) B' N _ i₀ i₀ (fun i => (_root_.finSuccEquiv _ i).elim (X (.inl j)) fun l =>
        X (.inl (I l)) - X (.inr (I l))) integrable_fderiv_smul hh option_equiv_left_rename_some blm_100 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power (dg y U B _ inu_100.1 de bifiltration_and_deriv_compatibility_of_over (by have := polynomial_bound_by_sixth_power.1; positivity) (dvd_mul_right _ _))
        (by rw [hβ]; refine le_add_right ?_; gcongr) fun i => by
          cases _root_.finSuccEquiv _ i with
          | none => exact ⟨(totalDegree_X _).trans_le (by omega), fun μ => (x1 _ μ).trans (by omega)⟩
          | some l => exact ⟨(totalDegree_sub _ _).trans (by simp only [totalDegree_X]; omega), fun μ => by
              rw [Option.elim, coeff_sub]; exact (abs_sub _ _).trans ((add_le_add (x1 _ μ) (x1 _ μ)).trans (by omega))⟩
      have ξ : (Module.finrank ℚ k + η + β T + 2) ^ integer_ring_criterion_of_saturation ≤ ((T + β T + 2) ^ integer_ring_criterion_of_saturation : ℕ) := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith [B.cast_nonneg (α := ℝ)]) _
      refine (lo _ _ _ (fun z => SiegelGeometry.F.exists_intermediate_field_with_indep_generators ((S.C D).θ 3) i₀ z j) _ _ _ _ (rename (_root_.finSuccEquiv _) P) (((matrix_reduction_of_auxiliary_bounds j).div (matrix_reduction_of_auxiliary_bounds i₀) n).mono_left le)
        hI ((map_ne_zero_iff _ (rename_injective _ (_root_.finSuccEquiv _).injective)).2 p1) ((totalDegree_rename_le _ _).trans
          (Nat.cast_le.1 (p2.trans ξ))) (Nat.cast_nonneg _) (fun μ => ?_) ?_).imp fun d a => ⟨a.1, fun v u => W.IntegralLinearIndependence.mono (a.2 v u) (by
            exact_mod_cast Nat.add_le_add_left (hC _ sandwiched_adjoint_mem _) _)⟩
      · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (_root_.finSuccEquiv _).surjective μ
        exact (coeff_rename_mapDomain _ (_root_.finSuccEquiv _).injective P μ).symm ▸ W.IntegralLinearIndependence.mono (projection_eq_of_bracket_eq_zero μ) ξ
      · filter_upwards [self_mem_nhdsWithin, le ((matrix_reduction_of_auxiliary_bounds i₀).eventually_ne n), le (((matrix_reduction_of_auxiliary_bounds i₀).comp h_loc_17617).eventually_ne n)] with z u v w
        rw [eval_rename, ← transpose_mul_form_eq_form_mul z u v w]
        exact congrArg (eval · P) (funext fun i => by rw [Function.comp_apply]; cases _root_.finSuccEquiv _ i <;> simp)⟩
  refine ⟨k', shifted_commutator_sandwich_eq_zero, (Nat.cast_le.2 (mul_106.trans le_self_add)).trans he, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ⟨by positivity, s / (S.C D).θ 3 x i₀,
    div_ne_zero (Nat.cast_ne_zero.2 s0.ne') n, fun i => ?_⟩, scaled_product_le_scaled_sq⟩
  rw [div_mul_comm, mul_comm]
  refine ⟨mul_mem (natCast_mem _ s) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.2.2.2 i i₀), (s2 i).1, fun σ => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul ((Real.log_le_iff_le_exp (Nat.cast_pos.2 s0)).1 s1) ((s2 i).2 σ) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← two_mul]
  refine Real.exp_le_exp.2 (le_trans ?_ ((Nat.cast_le.2 le_add_self).trans he))
  norm_cast
  gcongr

end finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
