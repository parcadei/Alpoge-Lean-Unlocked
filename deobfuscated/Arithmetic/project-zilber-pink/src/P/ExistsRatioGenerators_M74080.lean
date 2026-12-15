import P.BoundedIntegralWeightedCoeff_M59708
import P.ExistsUniformValuationBoundOfIsAlgebra_M42333

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.LevelEliminationConditions.H
export finite_scale_index.smooth_action_condition_1 (BoundedAlgebraicInteger bounded_complex_family galois_label_integrality_condition BoundedArithmeticTheta WeightedIrreducibilityBounds siegel_family_number_field_valuation_condition polynomial_group_condition polynomial_system_condition_28 square_corner_polynomial_hypothesis analytic_polynomial_condition_4 differential_growth_estimate EmbeddingParameters GaloisRigidEquations analytic_growth_hypothesis_1 kronecker_local_valuation_condition iterate_growth_polynomial_condition galois_rigid_equations_of_embedding_parameters Inv_100 number_field_absolute_value_comparison integral_differential_condition_2 differential_integrality_condition_2 even_theta_independence)
open MvPolynomial Matrix W W.IntegralPolynomials_2 polynomial_differential_condition_15.A polynomial_differentiation_condition_1.field_predicate
variable {A κ ι : Type} {β β' : ℝ} {d d' : ℕ}
theorem bounded_algebraic_integer_sum (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, BoundedAlgebraicInteger β (f i)) (c : s.card ≤ Real.exp β') : BoundedAlgebraicInteger (β' + β) (∑ i ∈ s, f i) := by
  simpa using smooth_action_condition_1.P.polynomial_expression_bound_map_of_monomials s 1 f h (by simpa using c)
theorem bounded_integer_sub {x y : ℂ} (a : BoundedAlgebraicInteger β x) (b : BoundedAlgebraicInteger β y) : BoundedAlgebraicInteger (2 + β) (x - y) := by
  have := bounded_algebraic_integer_sum (β := β) (β' := 2) Finset.univ (f := fun c : Bool => cond c x ((-1) ^ 1 * y))
    (fun i _ => by cases i; exacts [smooth_action_condition_1.P.root_weight_of_positive_form b 1, a]) (by simpa using ex 2)
  simpa [sub_eq_add_neg] using this
theorem bounded_family_sum {σ τ : Type} [Fintype ι] [Nonempty ι] {t : σ → ℂ} (t0 : t ≠ 0) {u : ι → τ → ℂ} (h : ∀ q, bounded_complex_family β (Sum.elim t (u q))) :
    bounded_complex_family (Fintype.card ι + Fintype.card ι * β) (Sum.elim t (∑ q, u q)) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  replace hi : t i ≠ 0 := hi
  choose s s0 s1 using fun q => (h q).2
  have k : ∀ q x, BoundedAlgebraicInteger β (s q * x) → BoundedAlgebraicInteger (Fintype.card ι * β) ((∏ q, s q * t i) / t i * x) := fun q x hx => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), mul_right_comm, mul_div_cancel_right₀ _ hi, mul_right_comm]
    refine smooth_action_condition_1.P.mono (smooth_action_condition_1.P.mul hx (smooth_action_condition_1.P.witt_filtration_finset_prod _ _ (fun _ => β) fun q _ => s1 q (.inl i))) (le_of_eq ?_)
    rw [Finset.add_sum_erase _ (fun _ => β) (Finset.mem_univ q)]
    simp
  refine ⟨fun e => hi (congrFun e (.inl i)), _, div_ne_zero ((Finset.prod_ne_zero_iff (s := .univ)).2 fun q _ => mul_ne_zero (s0 q) hi) hi, ?_⟩
  rintro (j | j)
  · exact smooth_action_condition_1.P.mono (k (Classical.arbitrary ι) _ (s1 _ (.inl j))) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [Sum.elim_inr, Finset.sum_apply, Finset.mul_sum]
    exact bounded_algebraic_integer_sum _ (fun q _ => k q _ (s1 q (.inr j))) (ex _)
theorem bounded_family_smul_1 {σ τ : Type} {t t' : σ → ℂ} (t0 : t ≠ 0) (t1 : t' ≠ 0) {u : τ → ℂ} {J : ℂ} (complex_block_matrix : J ≠ 0) (k : ℕ)
    (h : bounded_complex_family β (Sum.elim (fun i => t' i ^ k) u)) (h' : bounded_complex_family β' (Sum.elim t' (J • t))) :
    bounded_complex_family (β + k * β') (Sum.elim (fun i => t i ^ k) fun j => u j / J ^ k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 t1
  obtain ⟨-, s, s0, s1⟩ := h
  obtain ⟨-, r, tendsto_inv_pow_at_top_zero, r1⟩ := h'
  refine ⟨fun e => pow_ne_zero k hi (congrFun e (.inl i)), s * (t' i' * r * J) ^ k,
    mul_ne_zero s0 (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hi' tendsto_inv_pow_at_top_zero) complex_block_matrix)), ?_⟩
  rintro (j | j)
  · convert smooth_action_condition_1.P.mul (s1 (.inl i')) (smooth_action_condition_1.P.pow (r1 (.inr j)) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    ring
  · convert smooth_action_condition_1.P.mul (s1 (.inr j)) (smooth_action_condition_1.P.pow (r1 (.inl i')) k) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, mul_pow]
    field_simp

def valuation_tuple_equivalent (β : ℝ) (d : ℕ) (P : MvPolynomial κ ℂ) : Prop := P.IsHomogeneous d ∧ ∀ (b : ℝ) x, (∀ i, BoundedAlgebraicInteger b (x i)) → BoundedAlgebraicInteger (β + d * b) (eval x P)
variable {P P' : MvPolynomial κ ℂ}
theorem valuation_tuple_equivalent.mono (h : valuation_tuple_equivalent β d P) (l : β ≤ β') : valuation_tuple_equivalent β' d P := by
  exact ⟨h.1, fun b x hx => smooth_action_condition_1.P.mono (h.2 b x hx) (by linarith)⟩
theorem valuation_tuple_equivalent.pow (h : valuation_tuple_equivalent β d P) (n : ℕ) : valuation_tuple_equivalent (n * β) (n * d) (P ^ n) := by
  refine ⟨mul_comm d n ▸ h.1.pow n, fun b x hx => ?_⟩
  rw [map_pow]
  exact smooth_action_condition_1.P.mono (smooth_action_condition_1.P.pow (h.2 b x hx) n) (le_of_eq (by push_cast; ring))
theorem valuation_bound_sum_smul [Fintype ι] {u : ι → MvPolynomial κ ℂ} (h : ∀ i, valuation_tuple_equivalent 0 d (u i)) {c : ι → ℂ} (hc : ∀ i, BoundedAlgebraicInteger β (c i))
    (l : Fintype.card ι ≤ Real.exp β') : valuation_tuple_equivalent (β' + β) d (∑ i, c i • u i) := by
  refine ⟨(homogeneousSubmodule κ ℂ d).sum_mem fun i _ => Submodule.smul_mem _ _ (h i).1, fun b x hx => ?_⟩
  simp only [map_sum, smul_eval]
  exact smooth_action_condition_1.P.mono (bounded_algebraic_integer_sum _ (fun i _ => smooth_action_condition_1.P.mul (hc i) ((h i).2 b x hx)) l) (le_of_eq (by ring))
variable [Fintype κ]
theorem evaluation_tuple_equivalent [DecidableEq κ] (μ : FiniteEvaluationScheme κ d) : valuation_tuple_equivalent 0 d (local_congruence_of_intertwining μ) := by
  refine ⟨homogeneous_of_evaluation_scheme μ, fun b x hx => ?_⟩
  rw [local_congruence_of_intertwining, eval_monomial, one_mul, Finsupp.prod_pow]
  refine smooth_action_condition_1.P.mono (smooth_action_condition_1.P.witt_filtration_finset_prod _ _ (fun o => μ.1 o * b) fun o _ => smooth_action_condition_1.P.pow (hx o) _) ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, monomial_sum_eq_prod, zero_add]
theorem valuation_bound_of_coeff_bounds (h : P.IsHomogeneous d) (c : ∀ μ, BoundedAlgebraicInteger β (P.coeff μ)) : valuation_tuple_equivalent (Fintype.card κ * d + β) d P := by
  classical
  obtain ⟨v, rfl⟩ := exists_homogeneous_coordinates h
  refine valuation_bound_sum_smul evaluation_tuple_equivalent (fun μ => ?_) ?_
  · convert c μ.1
    rw [G, coeff_sum, Finset.sum_eq_single μ (fun ν _ hν => ?_) (by simp)]
    · simp [local_congruence_of_intertwining]
    · rw [local_congruence_of_intertwining, coeff_smul, coeff_monomial, ite_eq_right fun e => hν (Subtype.ext e), smul_zero]
  · rw [Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast card_evaluation_scheme_le κ d) (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp d) _)

theorem exists_ratio_generators {Y : Set A} {z : A → κ → ℂ} {e Δ Q m ρ : ℕ} {B : ℝ} (h : WeightedIrreducibilityBounds Y 1 z e Δ Q B) (constantZero_1 : 0 ≤ B) (exi_122 : 0 ≤ β) (hQ : d' + d ≤ Q)
    {E : Fin m → MvPolynomial κ ℂ} (hE : ∀ j, valuation_tuple_equivalent β d (E j)) (hρ : (m + 1) * (Δ * (d' + 1) ^ e) ≤ ρ) :
    ∃ N ≤ ρ, ∃ R : Fin N → Fin m → MvPolynomial κ ℂ, (∀ t j, valuation_tuple_equivalent (ρ + ρ * (2 + (β + Q * B) + ρ)) d' (R t j)) ∧
      (∀ t i j, ∀ y ∈ Y, eval (z y) (R t i * E j - R t j * E i) = 0) ∧ ∀ R' : Fin m → MvPolynomial κ ℂ,
        (∀ j, (R' j).IsHomogeneous d') → (∀ i j, ∀ y ∈ Y, eval (z y) (R' i * E j - R' j * E i) = 0) →
          ∃ c : Fin N → ℂ, ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = ∑ t, c t * eval (z y) (R t j) := by
  classical
  obtain ⟨S, sY, s1, s2⟩ := h.homogeneous_system_of_integral_extension
  choose! l analytic_at_of_local_condition l1 using s1
  obtain ⟨r, r1, I, ⟨J, derivation_coordinate_eq_sum⟩, deriv_eq_sub_base_value⟩ := exists_nonzero_balancing_minor (fun (y : Y) (μ : FiniteEvaluationScheme κ d') => eval (z y) (local_congruence_of_intertwining μ)) (Δ * (d' + 1) ^ e) fun r J blo_104 =>
    h.deg d' r (fun i => local_congruence_of_intertwining (J i)) (fun i => homogeneous_of_evaluation_scheme _) blo_104
  choose w hw using deriv_eq_sub_base_value J derivation_coordinate_eq_sum
  let R : (Fin m × Fin r → ℂ) → Fin m → MvPolynomial κ ℂ := fun x j => ∑ a, x (j, a) • local_congruence_of_intertwining (J a)
  have exists_residue_hom : ∀ x j, (R x j).IsHomogeneous d' := fun x j =>
    (homogeneousSubmodule κ ℂ d').sum_mem fun i _ => Submodule.smul_mem _ _ (homogeneous_of_evaluation_scheme _)
  have re : ∀ x j p, eval p (R x j) = ∑ a, x (j, a) * eval p (local_congruence_of_intertwining (J a)) := fun x j p => by simp only [R, map_sum, smul_eval]
  have r2 : ∀ x i j, (R x i * E j - R x j * E i).IsHomogeneous (d' + d) := fun x i j =>
    ((exists_residue_hom x i).mul (hE j).1).sub ((exists_residue_hom x j).mul (hE i).1)
  let a : S × Fin m × Fin m → Fin m × Fin r → ℂ := fun p q =>
    (if q.1 = p.2.1 then eval (l p.1 • z p.1) (local_congruence_of_intertwining (J q.2)) * eval (l p.1 • z p.1) (E p.2.2) else 0) -
      if q.1 = p.2.2 then eval (l p.1 • z p.1) (local_congruence_of_intertwining (J q.2)) * eval (l p.1 • z p.1) (E p.2.1) else 0
  have a1 : ∀ p x, a p ⬝ᵥ x = l p.1 ^ (d' + d) * eval (z p.1) (R x p.2.1 * E p.2.2 - R x p.2.2 * E p.2.1) := fun p x => by
    rw [← ev_algebra_map_mul (r2 x _ _), map_sub, map_mul, map_mul, re, re]
    simp only [a, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have a2 : ∀ (y : S) μ j (c : Prop) [Decidable c], BoundedAlgebraicInteger (β + Q * B)
      (if c then eval (l y • z y) (local_congruence_of_intertwining (d := d') μ) * eval (l y • z y) (E j) else 0) := fun y μ j c _ => by
    have k : ∀ i, BoundedAlgebraicInteger B ((l y • z y) i) := fun i => by simpa using l1 y y.2 i
    split_ifs
    · refine smooth_action_condition_1.P.mono (smooth_action_condition_1.P.mul ((evaluation_tuple_equivalent μ).2 B _ k) ((hE j).2 B _ k)) ?_
      have : ((d' + d : ℕ) : ℝ) * B ≤ Q * B := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) constantZero_1
      push_cast at this
      linarith
    · exact smooth_action_condition_1.P.exists_bounded_local_ideal_expansion
  have c1 : Fintype.card (Fin m × Fin r) ≤ ρ := by
    simpa using (Nat.mul_le_mul m.le_succ r1).trans hρ
  have fr : ∀ V : Submodule ℂ (Fin m × Fin r → ℂ), Module.finrank ℂ V ≤ ρ := fun V =>
    (Submodule.finrank_le _).trans ((Module.finrank_fintype_fun_eq_card ℂ).le.trans c1)
  have sp := smooth_action_condition_1.P.integral_linear_independence _ _ a _ ρ (by positivity) (fun p q => bounded_integer_sub (a2 _ _ _ _) (a2 _ _ _ _)) (fr _)
  obtain ⟨v, v1, v2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, BoundedAlgebraicInteger (ρ * (2 + (β + Q * B) + ρ)) (v j)}
  refine ⟨_, fr _, fun t => R (v t), fun t j => valuation_bound_sum_smul (fun _ => evaluation_tuple_equivalent _) (fun _ => (v1 t).2 _) (le_trans ?_ (ex _)),
    fun t i j => s2 _ hQ _ (r2 _ i j) fun y hy => ?_, fun R' h1 h2 => ?_⟩
  · rw [Fintype.card_fin]
    exact Nat.cast_le.2 (r1.trans ((Nat.le_mul_of_pos_left _ m.succ_pos).trans hρ))
  · exact (mul_eq_zero.1 ((a1 (⟨y, hy⟩, i, j) _).symm.trans ((v1 t).1 _))).resolve_left (pow_ne_zero _ (analytic_at_of_local_condition y hy))
  · choose u hu using fun j => exists_homogeneous_coordinates (h1 j)
    let x : Fin m × Fin r → ℂ := fun q => ∑ μ, u q.1 μ * w μ q.2
    have x1 : ∀ j, ∀ y ∈ Y, eval (z y) (R' j) = eval (z y) (R x j) := fun j y hy => by
      rw [← hu, eval_expansion_dot_product, re]
      simp only [x, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      beta_reduce
      rw [hw μ ⟨y, hy⟩, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (v2.ge (sp x fun p => by
      have := h2 p.2.1 p.2.2 _ (sY p.1.2)
      rw [a1]
      simp only [map_sub, map_mul, x1 _ _ (sY p.1.2)] at this ⊢
      rw [this, mul_zero]))
    refine ⟨c, fun j y hy => ?_⟩
    rw [x1 j y hy, ← hc]
    simp only [re, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end finite_scale_index.polynomial_differentiation_condition_1.LevelEliminationConditions.H
