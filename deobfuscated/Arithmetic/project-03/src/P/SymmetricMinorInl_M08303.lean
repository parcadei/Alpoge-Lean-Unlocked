import P.OrbitTermInr_M08914
import P.ExistsCombinedThetaData_M75242
import P.FiniteMatrixEstimateHolds_M02584
import P.ExistsBoundedCounterexampleCondition_M25243

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

variable {g M : ℕ}

private noncomputable def quadratic_exponent (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (place_degree_bound v) fun i => (v i + k).natAbs ^ 2)

private theorem nat_abs_le_monomial_degree (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (quadratic_exponent k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem theta_phase_factorization (e : Bool) (b : FiniteRelationWitnesses (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
      (ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ if e then (symmetric_coordinate_matrix M ξ).2 else 0)) * term (symmetric_coordinate_matrix M ξ).1 (field_range_le_of_ratios_generate b) l) =
      ex ((fun i => 2 * (l i : ℂ) + (field_range_le_of_ratios_generate b).1 i) ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2) *
        prod_units_zpow (quadratic_exponent (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, quadratic_exponent k v s * ξ s =
      exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ exists_pos_period_on M (ξ ∘ .inl) *ᵥ exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, quadratic_form_eq_weighted_sum h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ (symmetric_coordinate_matrix M ξ).1 *ᵥ exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l =
      exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ exists_pos_period_on M (ξ ∘ .inl) *ᵥ exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [symmetric_coordinate_matrix, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, prod_units_zpow, prod_units_zpow, h1]
  cases e with
  | false =>
    simp only [ex, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero, one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ (symmetric_coordinate_matrix M ξ).2) + ∑ s, symmetric_exponent_vector g M s * ξ s := by
      simp only [Fintype.sum_sum_type, symmetric_exponent_vector, symmetric_coordinate_matrix, dotProduct, ← h, Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ex, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem polynomial_growth_lattice_bound (e : Bool) (b : FiniteRelationWitnesses (Fin g) M) (t : genus_indexed_polynomial_family g) {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * quadratic_feature_vector e x t = p v) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} (A + 2 * g) fun ξ =>
      (if e then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) *
        (c * theta_summand_1 e (symmetric_coordinate_matrix M ξ).1 (if e then (symmetric_coordinate_matrix M ξ).2 else 0) (field_range_le_of_ratios_generate b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have wed_100 : ∀ l i, (M : ℂ) * exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [exists_uniform_model_threshold, field_range_le_of_ratios_generate, v]
    push_cast
    field_simp
  have h_loc_5629 : ∀ ξ l, p (v l) * ex ((fun i => 2 * (l i : ℂ) + (field_range_le_of_ratios_generate b).1 i) ⬝ᵥ complex_of_rooted_direction_system (field_range_le_of_ratios_generate b).2) *
      prod_units_zpow (quadratic_exponent (if e then M else 0) (v l)) ξ =
      (if e then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) * (c * (quadratic_feature_vector e (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l) t *
        (ex (2 * (exists_uniform_model_threshold (field_range_le_of_ratios_generate b) l ⬝ᵥ if e then (symmetric_coordinate_matrix M ξ).2 else 0)) *
          term (symmetric_coordinate_matrix M ξ).1 (field_range_le_of_ratios_generate b) l))) := fun ξ l => by
    rw [mul_assoc, ← theta_phase_factorization e b (wed_100 l), ← hw _ _ (wed_100 l)]
    ring
  simp only [theta_summand_1, ← tsum_mul_left, ← h_loc_5629]
  refine bounded_degree_series_estimate (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((ele_100.power_series_condition_map (p (v l))).mul (.degree_one_of_finite_order (period_coordinate_pairing_formula b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (nat_abs_le_monomial_degree _ (v l)))
  · obtain ⟨s, hs, hl⟩ := exists_finset_lattice_box b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ nat_abs_le_monomial_degree _ (v l) i⟩
  · simp only [h_loc_5629]
    exact ((norm_theta_term_formula hξ.2 e _ (field_range_le_of_ratios_generate b) t).of_norm.mul_left _).mul_left _

private theorem TwoSidedPhaseData.bounded_polynomial_repr_of_growth (hM : M ≠ 0) (s : TwoSidedPhaseData g M) (r : theta_coordinate_index g M)
    (t : genus_indexed_polynomial_family g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * quadratic_feature_vector r.isRight x t = p v) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) * (c * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.phase_pow_eq_one r⟩
  have h2 (b : FiniteRelationWitnesses (Fin g) M) : IsOfFinOrder (complex_relation_coefficient b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, relation_factor_pow_eq_one b⟩
  cases r with
  | inl b =>
    refine (((polynomial_growth_lattice_bound false (s.left b) t hp hw).mul_mem_add_filtration (h2 (s.left b))).mul_mem_add_filtration h1).congr
      fun ξ hξ => ?_
    simp only [exists_complementary_rank_minor, Sum.map_inl, theta_relation_eq_smul hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((polynomial_growth_lattice_bound true (s.right b) t hp hw).mul_mem_add_filtration (h2 (s.right b))).mul_mem_add_filtration h1).congr
      fun ξ hξ => ?_
    simp only [exists_complementary_rank_minor, Sum.map_inr, orbit_term_inr hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true]
    ring

theorem TwoSidedPhaseData.symmetric_minor_inl (hM : M ≠ 0) (s : TwoSidedPhaseData g M) (r : theta_coordinate_index g M) (e : Bool) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r (.inl (.inl e)) := by
  have key := s.bounded_polynomial_repr_of_growth hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ => if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [quadratic_feature_vector]
  simpa only [one_mul, zero_add] using key

private theorem TwoSidedPhaseData.theta_phase_coordinate_identity (hM : M ≠ 0) (s : TwoSidedPhaseData g M) (r : theta_coordinate_index g M)
    (t : genus_indexed_polynomial_family g) : has_bounded_polynomial_representation_1 {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ else 1) * (M ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.bounded_polynomial_repr_of_growth hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [quadratic_feature_vector]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.bounded_polynomial_repr_of_growth hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [quadratic_feature_vector]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.bounded_polynomial_repr_of_growth hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [quadratic_feature_vector, Int.cast_mul, ← h]
      ring

theorem TwoSidedPhaseData.symmetric_coordinate_card_bound (hM : M ≠ 0) (s : TwoSidedPhaseData g M) {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : ι → theta_coordinate_index g M) (u : ι → genus_indexed_polynomial_family g) :
    has_bounded_polynomial_representation_1 {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1} (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      prod_units_zpow (symmetric_exponent_vector g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)).det ^ 4) := by
  have dif_105 := has_bounded_polynomial_representation_1.det (F := fun ξ => of fun i j => (if (f i).isRight then prod_units_zpow (symmetric_exponent_vector g M) ξ
    else 1) * (M ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j))) fun i j => s.theta_phase_coordinate_identity hM (f i) (u j)
  refine (dif_105.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end NumberFieldEmbeddings_1
