import P.IsHypersurfacePresentation_M70067
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.C
open MvPolynomial Module Matrix AlgebraicCoordinates_1.admissible_local_sections
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1)
noncomputable section
variable {f : MonomialPhaseOperator 2} {R n J m : ℕ} {ι : Fin 3 → is_polynomial_map 1} {q : is_polynomial_map 2} {A : Fin 2 → is_polynomial_map 2}

theorem iterated_bound_of_le {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := box_integer_coordinates (growth_comp_le h) hn le_rfl
theorem cubic_splitting_bound {j k x y : ℕ} (h : T k x ≤ y) : T (j + k) x ≤ T j y :=
  (map_polynomial_map j k _).symm.trans_le (matrix_diff_mono _ (h.trans (Nat.le_add_right _ _)))
theorem power_series_map_of_derivations : general_type_finite_sup_condition := fun f R c j k => by
  induction k with
  | zero => exact fun _ => ⟨by rw [pow_zero]; rfl, 1, one_ne_zero, fun i => (E291425.DifferentialLieComparison.pull_identity _).trans
      (by rw [map_one, one_mul]; exact (bind₁_X_right _ i).symm)⟩
  | succ k ih =>
    intro h
    obtain ⟨d1, a, a0, e⟩ := ih (by omega)
    obtain ⟨d2, -, x, x0, e'⟩ := c.step (j + k) (by omega)
    refine ⟨?_, x * a ^ f.d, mul_ne_zero x0 (pow_ne_zero _ a0), fun i => ?_⟩
    · rw [AlgebraicCoordinates_1.admissible_local_sections.comp, E291425.DifferentialLieComparison.comparison_degree_mul, mul_assoc, ← add_assoc, d2, mul_left_comm, d1]; ring
    · rw [AlgebraicCoordinates_1.admissible_local_sections.comp, E291425.DifferentialLieComparison.pull_comp, ← add_assoc, e', map_mul, algHom_C, algebraMap_eq, map_mul, mul_assoc, map_pow]
      refine congrArg _ ((bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · (f.F i)) (funext e)).trans
        (E291425.aeval_smul_of_homogeneous_3 (f.hom i) (C a) _)).trans (congrArg _ (bind₁_bind₁ _ _ _).symm)))
theorem phase_pow_pow (f : MonomialPhaseOperator 2) (l k : ℕ) : (f.pow l).pow k = f.pow (l * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, f.iterate_add_1, ← ih]; rfl
theorem witt_lift_and_cartier_image (ι : Fin 3 → is_polynomial_map 1) (t : number_field_coordinates 1) (G : is_polynomial_map 2) : eval (field_range_le_of_ratios_generate ι t) G = eval t (bind₁ ι G) := (AlgebraicCoordinates_1.eval_bind_2 _ _ _).symm
theorem eval_eq_zero_iff_dvd (h : IntegralFieldRealization m ι q) {G : is_polynomial_map 2} {e : ℕ} (g : G.IsHomogeneous e) : bind₁ ι G = 0 ↔ q ∣ G := by
  rcases eq_or_ne G 0 with rfl | n
  · simp
  · exact (homogeneous_descent_of_ratio_generation base_field m ι q h).1 G (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous g n).1
theorem homogeneous_linear_combination {e : ℕ} (a : SurjectiveParabolicLieEndomorphism e A) (c : Fin 2 → base_field) : (∑ i, c i • A i).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun i _ => (homogeneousSubmodule _ base_field e).smul_mem _ (a i)
theorem ideal_tuple_iff (h : IntegralFieldRealization m ι q) {e : ℕ} (a : SurjectiveParabolicLieEndomorphism e A) : ideal_tuple_condition 0 ι A ↔ polynomial_map_pair_and_map_condition A q := by
  have k : ∀ c : Fin 2 → base_field, bind₁ ι (∑ i, c i • A i) = ∑ i, C (c i) * bind₁ ι (A i) := fun c => by
    simp only [map_sum, smul_eq_C_mul, map_mul, bind₁_C_right]
  refine ⟨fun ⟨k', x, com_109, x0, x1, deformed_anticommutator⟩ => ?_, fun ⟨c, c0, d⟩ => ⟨0, fun i => C (c i), le_rfl, fun z => c0 (funext fun i =>
    C_eq_zero.1 (congrFun z i)), fun i => isHomogeneous_C _ _, (k c).symm.trans ((eval_eq_zero_iff_dvd h (homogeneous_linear_combination a c)).2 d)⟩⟩
  have e : ∀ i, x i = C ((x i).coeff 0) := fun i =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((x1 i).totalDegree_le.trans com_109))
  exact ⟨fun i => (x i).coeff 0, fun z => x0 (funext fun i => (e i).trans (C_eq_zero.2 (congrFun z i))),
    (eval_eq_zero_iff_dvd h (homogeneous_linear_combination a _)).1 ((k _).trans (by simpa only [← e] using deformed_anticommutator))⟩
theorem total_degree_of_integral_realization (h : IntegralFieldRealization m ι q) : q.totalDegree = m := h.hom.2.totalDegree h.prime.ne_zero
theorem ideal_tuple_condition.le (h : IntegralFieldRealization m ι q) {e : ℕ} (a : SurjectiveParabolicLieEndomorphism e A) (i : LinearIndependent base_field A) (d : ideal_tuple_condition 0 ι A) : m ≤ e :=
  let ⟨c, c0, d⟩ := (ideal_tuple_iff h a).1 d
  ((total_degree_of_integral_realization h).ge.trans (totalDegree_le_of_dvd_of_isDomain d fun z => c0 (funext (Fintype.linearIndependent_iff.1 i c z)))).trans
    (homogeneous_linear_combination a c).totalDegree_le
theorem ScaledLaurentMonomialData.bound_of_disjoint_prime_supports (c : ScaledLaurentMonomialData f R) {S : Finset ℕ} {G : is_polynomial_map 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R ∧ c.q j ∣ G) :
    ∑ j ∈ S, c.m j ≤ G.totalDegree := by
  have d := Finset.prod_dvd_of_isRelPrime (t := S) (s := c.q) (fun i a j b e => (c.pr i).prime.irreducible.isRelPrime_iff_not_dvd.2
    fun x => e (c.ne i (h i a).1 j (h j b).1 x)) fun j a => (h j a).2
  exact ((IsHomogeneous.prod S c.q c.m fun j _ => (c.pr j).hom.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun j _ => (c.pr j).prime.ne_zero)).ge.trans (totalDegree_le_of_dvd_of_isDomain d g)
theorem ScaledLaurentMonomialData.card_le_mul_of_cover (c : ScaledLaurentMonomialData f R) (S : Finset ℕ) : S.card ≤ ∑ j ∈ S, c.m j :=
  (Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun j _ => (c.pr j).localized_indicator_weight_sub_eq)
theorem ScaledLaurentMonomialData.projection_of_general_position (c : ScaledLaurentMonomialData f R) {S : Finset ℕ} {G : is_polynomial_map 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R) (l : G.totalDegree < S.card) :
    ∃ j ∈ S, ¬ c.q j ∣ G := by
  by_contra! k
  exact l.not_ge ((c.card_le_mul_of_cover S).trans (c.bound_of_disjoint_prime_supports g fun j a => ⟨h j a, k j a⟩))
theorem ChainMatrixConditions.chain_degree_pos (c : ChainMatrixConditions f n J) : 0 < c.D := (c.pr 0).localized_indicator_weight_sub_eq.trans_le (c.le 0 (Nat.zero_le _))
theorem ChainMatrixConditions.norm_kronecker_eq_mul (c : ChainMatrixConditions f n J) {x : ℕ} (h : f.d ^ x ≤ n) : x ≤ J := (Nat.pow_le_pow_iff_right c.cont_diff_at_smul_fderiv_apply.1).1
  (h.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos c.chain_degree_pos)).trans c.exi_138))
theorem ChainMatrixConditions.le_chain_index (c : ChainMatrixConditions f n J) {x k y : ℕ} (h : x ≤ T k y) (d : f.d ≤ T k y) (l : T (k + 2) y ≤ n) : x ≤ J :=
  c.norm_kronecker_eq_mul ((flat_local_transfer_1 2 k ((Le.measure_singleton_eq_zero d).pow (Le.measure_singleton_eq_zero h))).trans l)
theorem iterated_derivative_eval_zero (f : MonomialPhaseOperator 2) {k : ℕ} {y : number_field_coordinates 2} (h : eval y (f.pow k).exists_section_derivative_matrix = 0) : ∃ s, eval (f.cont_diff_at_complex_linear_apply^[s] y) f.exists_section_derivative_matrix = 0 := by
  rw [f.iterate_derivative_eq_prod_pullback, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨s, -, h⟩ := h
  exact ⟨s, f.pow_apply_eq_iterate_1 s y ▸ ((f.pow s).aeval_pull y _).symm.trans h⟩

end
end ArithmeticPolynomials_5.C
