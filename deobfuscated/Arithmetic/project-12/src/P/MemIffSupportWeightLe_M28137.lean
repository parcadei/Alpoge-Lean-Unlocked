module
public import P.ExistsUniformTraceBound_M44118
public import Q.ArithmeticAction_M54411

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem finite_place_prime_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
private theorem weight_single_1 (ω : ι → ℝ) (v : RelationTerm dep) (k : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v k) = k * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem adjoint_degree_zero (ω : ι → ℝ) : finrank_adjoin_le_card_of_galois_labels p ω (0 : Mat_100 dep) = 0 := map_zero _

omit [Fact p.Prime] in
private theorem weight_eq_support_sum_1 (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem weight_add_1 (ω₁ ω₂ : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => ω₁ l + ω₂ l) a = finrank_adjoin_le_card_of_galois_labels p ω₁ a + finrank_adjoin_le_card_of_galois_labels p ω₂ a := by
  simp only [weight_eq_support_sum_1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem compatible_level_operator_bound [DecidableEq ι] (l : ι) : exists_ring_maps_with_nilpotent_images p (0 : Mat_100 dep) l = 0 := map_zero _

omit [Fact p.Prime] in
private theorem refinement_add [DecidableEq ι] (a b : Mat_100 dep) (l : ι) : exists_ring_maps_with_nilpotent_images p (a + b) l = exists_ring_maps_with_nilpotent_images p a l + exists_ring_maps_with_nilpotent_images p b l :=
  map_add _ _ _

omit [Fact p.Prime] in
private theorem relation_weight_single [DecidableEq ι] (v : RelationTerm dep) (k : ℕ) (l : ι) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  rw [exists_ring_maps_with_nilpotent_images, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]

theorem monic_division_degree_bound_pos (v : RelationTerm dep) : 0 < exists_monic_division_degree_bound p v := by
  exact div_pos (pow_pos finite_place_prime_pos _) (pow_pos finite_place_prime_pos _)
theorem relation_term_degree_le_one (v : RelationTerm dep) : exists_monic_division_degree_bound p v ≤ 1 := by
  rw [exists_monic_division_degree_bound, div_le_one (pow_pos finite_place_prime_pos _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
theorem support_partial_degree_add (ω : ι → ℝ) (a b : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p ω (a + b) = finrank_adjoin_le_card_of_galois_labels p ω a + finrank_adjoin_le_card_of_galois_labels p ω b := map_add _ _ _
theorem degree_nonneg_of_effective {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : Mat_100 dep) : 0 ≤ finrank_adjoin_le_card_of_galois_labels p ω a := by
  rw [weight_eq_support_sum_1]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (monic_division_degree_bound_pos v).le)
theorem adjoint_bound_mono {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p ω a ≤ finrank_adjoin_le_card_of_galois_labels p ω' a := by
  rw [weight_eq_support_sum_1, weight_eq_support_sum_1]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (monic_division_degree_bound_pos v).le) (Nat.cast_nonneg _)
theorem adjoint_weight_one_eq_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ l, ω l * ((exists_ring_maps_with_nilpotent_images p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [adjoint_degree_zero, compatible_level_operator_bound]
  | add a b ha hb =>
    rw [support_partial_degree_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [refinement_add]; push_cast; ring
  | single v k =>
    rw [weight_single_1, Finset.sum_eq_single v.1.1]
    · rw [relation_weight_single, ite_eq_left rfl, exists_monic_division_degree_bound]; push_cast; ring
    · intro l _ hl
      rw [relation_weight_single, ite_eq_right hl.symm]; simp
    · simp
theorem finite_bounded_adjoint_span [Finite ι] (γ : ℝ) : {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ}.Finite := by
  classical
  let b : Mat_100 dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / exists_monic_division_degree_bound p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 (a.erase v) + finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v (a v)) := by
    rw [← support_partial_degree_add, Finsupp.erase_add_single]
  have h_mem_588 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 (a.erase v) := degree_nonneg_of_effective (fun _ => zero_le_one) _
  have wed_100 : (a v : ℝ) * exists_monic_division_degree_bound p v ≤ γ := by
    have ha' : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ γ := ha
    rw [hsplit, weight_single_1, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / exists_monic_division_degree_bound p v⌉₊ : ℕ) := ((le_div_iff₀ (monic_division_degree_bound_pos v)).2 wed_100).trans (Nat.le_ceil _)
  exact_mod_cast hceil

section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : Pol_101 K dep}

theorem mem_iff_support_weight_le : Q ∈ weight_filtration_1 p dep K ω γ ↔ ∀ a ∈ Q.support, finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ := Iff.rfl
theorem mem_weighted_submodule_iff_support : Q ∈ weight_filtration p dep K ω γ ↔ ∀ a ∈ Q.support, finrank_adjoin_le_card_of_galois_labels p ω a < γ := Iff.rfl
theorem mem_filtration_iff_support : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ finrank_adjoin_le_card_of_galois_labels p ω a := Iff.rfl
theorem mem_weight_submodule_iff : Q ∈ weighted_polynomial_space p dep K ω γ ↔ ∀ a ∈ Q.support, γ < finrank_adjoin_le_card_of_galois_labels p ω a := Iff.rfl
theorem mem_weighted_polynomial_subspace_iff : Q ∈ weighted_polynomial_subspace p dep K ω γ ↔ ∀ a ∈ Q.support, finrank_adjoin_le_card_of_galois_labels p ω a = γ := Iff.rfl

theorem exists_add_of_mem_mul_support {a : Mat_100 dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩
theorem mul_mem_weight_filtration_add_2 (h : Q ∈ weight_filtration_1 p dep K ω γ) (h' : R ∈ weight_filtration_1 p dep K ω γ') : Q * R ∈ weight_filtration_1 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (support_partial_degree_add ω b c).trans_le (add_le_add (mem_iff_support_weight_le.1 h b hb) (mem_iff_support_weight_le.1 h' c hc))
theorem mul_mem_weight_filtration_of_mixed_mem (h : Q ∈ weight_filtration_1 p dep K ω γ) (h' : R ∈ weight_filtration p dep K ω γ') : Q * R ∈ weight_filtration p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (support_partial_degree_add ω b c).trans_lt (add_lt_add_of_le_of_lt (mem_iff_support_weight_le.1 h b hb) (mem_weighted_submodule_iff_support.1 h' c hc))
theorem mul_mem_weighted_submodule (h : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ) (h' : R ∈ weighted_polynomial_submodule_1 p dep K ω γ') : Q * R ∈ weighted_polynomial_submodule_1 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (add_le_add (mem_filtration_iff_support.1 h b hb) (mem_filtration_iff_support.1 h' c hc)).trans_eq (support_partial_degree_add ω b c).symm
theorem mul_mem_weighted_polynomial_space (h : Q ∈ weighted_polynomial_space p dep K ω γ) (h' : R ∈ weighted_polynomial_submodule_1 p dep K ω γ') : Q * R ∈ weighted_polynomial_space p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (add_lt_add_of_lt_of_le (mem_weight_submodule_iff.1 h b hb) (mem_filtration_iff_support.1 h' c hc)).trans_eq (support_partial_degree_add ω b c).symm
theorem mul_mem_filtration_add (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) (h' : R ∈ weighted_polynomial_subspace p dep K ω γ') : Q * R ∈ weighted_polynomial_subspace p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_of_mem_mul_support ha
  exact (support_partial_degree_add ω b c).trans (congrArg₂ (· + ·) (mem_weighted_polynomial_subspace_iff.1 h b hb) (mem_weighted_polynomial_subspace_iff.1 h' c hc))

omit [Fact p.Prime] in
private theorem weight_eq_zero_of_mem_one_support {a : Mat_100 dep} (ha : a ∈ (1 : Pol_101 K dep).support) : finrank_adjoin_le_card_of_galois_labels p ω a = 0 := by
  rw [← C_1] at ha
  rw [MultivariatePolynomial_2.PolynomialRelations_4.eq_zero_of_mem_constant_support ha, adjoint_degree_zero]

theorem pow_mem_weight_filtration_4 (h : Q ∈ weight_filtration_1 p dep K ω γ) (k : ℕ) : Q ^ k ∈ weight_filtration_1 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_iff_support_weight_le.2 fun a ha => (weight_eq_zero_of_mem_one_support ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weight_filtration_add_2 ih h
theorem pow_mem_weighted_submodule (h : Q ∈ weighted_polynomial_submodule_1 p dep K ω γ) (k : ℕ) : Q ^ k ∈ weighted_polynomial_submodule_1 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_filtration_iff_support.2 fun a ha => (weight_eq_zero_of_mem_one_support ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weighted_submodule ih h
theorem pow_mem_weighted_polynomial_subspace (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) (k : ℕ) : Q ^ k ∈ weighted_polynomial_subspace p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weighted_polynomial_subspace_iff.2 fun a ha => weight_eq_zero_of_mem_one_support ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_filtration_add ih h

variable [Fintype ι] [DecidableEq ι]

private theorem weight_sub_identity {I a : Mat_100 dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, finrank_adjoin_le_card_of_galois_labels p ω a = finrank_adjoin_le_card_of_galois_labels p ω b - finrank_adjoin_le_card_of_galois_labels p ω I := by
  obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [adjoint_weight_one_eq_sum, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring

private theorem adjoin_rank_mono (hω : ∀ l, 0 ≤ ω l) {y : WittCoordinateLift p ι K} {a : Mat_100 dep} (ha : a ∈ (trdeg_of_independent_coordinate_polynomials dep K y Q).support) :
    ∃ b ∈ Q.support, finrank_adjoin_le_card_of_galois_labels p ω a ≤ finrank_adjoin_le_card_of_galois_labels p ω b := by
  obtain ⟨b, hb, e, -⟩ := valuation_refinement_congr ha
  refine ⟨b, hb, ?_⟩
  rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl : (exists_ring_maps_with_nilpotent_images p a l : ℝ) ≤ exists_ring_maps_with_nilpotent_images p b l := Nat.cast_le.2 (e l)
  have hp : (0 : ℝ) < p := finite_place_prime_pos
  gcongr

private theorem adjoin_rank_eq_of_support {y : WittCoordinateLift p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : Mat_100 dep}
    (ha : a ∈ (trdeg_of_independent_coordinate_polynomials dep K y Q).support) : ∃ b ∈ Q.support, finrank_adjoin_le_card_of_galois_labels p ω a = finrank_adjoin_le_card_of_galois_labels p ω b := by
  obtain ⟨b, hb, -, e⟩ := valuation_refinement_congr ha
  refine ⟨b, hb, ?_⟩
  rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]

theorem derivative_mem_weight_filtration_2 (I : Mat_100 dep) (h : Q ∈ weight_filtration_1 p dep K ω γ) : D p K I Q ∈ weight_filtration_1 p dep K ω (γ - finrank_adjoin_le_card_of_galois_labels p ω I) := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_sub_identity ha ω
  linarith [mem_iff_support_weight_le.1 h b hb]
theorem derivative_mem_weighted_subspace (I : Mat_100 dep) (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) : D p K I Q ∈ weighted_polynomial_subspace p dep K ω (γ - finrank_adjoin_le_card_of_galois_labels p ω I) := by
  refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_sub_identity ha ω
  rw [e, mem_weighted_polynomial_subspace_iff.1 h b hb]
theorem weight_filtration_preserved (hω : ∀ l, 0 ≤ ω l) (y : WittCoordinateLift p ι K) (h : Q ∈ weight_filtration p dep K ω γ) : trdeg_of_independent_coordinate_polynomials dep K y Q ∈ weight_filtration p dep K ω γ := by
  refine mem_weighted_submodule_iff_support.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := adjoin_rank_mono hω ha
  exact e.trans_lt (mem_weighted_submodule_iff_support.1 h b hb)

omit [Fintype ι] [DecidableEq ι] in
private theorem weighted_membership_iff {y : WittCoordinateLift p ι K} : Q ∈ weight_filtration_submodule dep K y ω γ ↔ trdeg_of_independent_coordinate_polynomials dep K y Q ∈ weighted_polynomial_space p dep K ω γ := Iff.rfl

theorem eval_derivative_eq_zero {y : WittCoordinateLift p ι K} :
    Q ∈ weight_filtration_submodule dep K y ω γ ↔ ∀ I : Mat_100 dep, finrank_adjoin_le_card_of_galois_labels p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  rw [weighted_membership_iff, mem_weight_submodule_iff]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, coeff_eq_eval_derivative, ← not_le, not_imp_not]
theorem zero_lift_eq_weighted_space : weight_filtration_submodule dep K (0 : WittCoordinateLift p ι K) ω γ = weighted_polynomial_space p dep K ω γ := by
  ext Q
  rw [weighted_membership_iff, period_action_zero, AlgHom.id_apply]
theorem mul_mem_weight_filtration_of_left_mem (hω : ∀ l, 0 ≤ ω l) {y : WittCoordinateLift p ι K} (h : Q ∈ weight_filtration_submodule dep K y ω γ) (R : Pol_101 K dep) :
    Q * R ∈ weight_filtration_submodule dep K y ω γ := by
  rw [weighted_membership_iff, map_mul, ← add_zero γ]
  exact mul_mem_weighted_polynomial_space (weighted_membership_iff.1 h) (mem_filtration_iff_support.2 fun a _ => degree_nonneg_of_effective hω a)
theorem monomial_mem_weight_filtration {y : WittCoordinateLift p ι K} (I : Mat_100 dep) (h : Q ∈ weight_filtration_submodule dep K y ω γ) :
    D p K I Q ∈ weight_filtration_submodule dep K y ω (γ - finrank_adjoin_le_card_of_galois_labels p ω I) := by
  rw [weighted_membership_iff, valuation_bound_commutes_derivative]
  refine mem_weight_submodule_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_sub_identity ha ω
  linarith [mem_weight_submodule_iff.1 (weighted_membership_iff.1 h) b hb]

private theorem weight_filtration_le_of_truncation_eq {y y' : WittCoordinateLift p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    weight_filtration_submodule dep K y ω γ ≤ weight_filtration_submodule dep K y' ω γ := by
  classical
  intro Q hQ
  let δ : WittCoordinateLift p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have hδ : trdeg_of_independent_coordinate_polynomials dep K y' = trdeg_of_independent_coordinate_polynomials dep K (δ + y) := by
    refine valuation_bound_range_eq fun l => ?_
    by_cases hl : ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [weighted_membership_iff, hδ, period_uniformization_add]
  refine mem_weight_submodule_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := adjoin_rank_eq_of_support (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (mem_weight_submodule_iff.1 (weighted_membership_iff.1 hQ) b hb).trans_eq e.symm

theorem weight_filtration_congr_1 {y y' : WittCoordinateLift p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    weight_filtration_submodule dep K y ω γ = weight_filtration_submodule dep K y' ω γ := by
  exact le_antisymm (weight_filtration_le_of_truncation_eq h) (weight_filtration_le_of_truncation_eq fun l hl => (h l hl).symm)
theorem mem_weight_filtration_submodule {y : WittCoordinateLift p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ weight_filtration_submodule dep K y ω (γ + γ')) (h' : Q ∈ weight_filtration p dep K ω₂ γ') : Q ∈ weight_filtration_submodule dep K y ω₁ γ := by
  refine weighted_membership_iff.2 (mem_weight_submodule_iff.2 fun a ha => ?_)
  have h1 : γ + γ' < finrank_adjoin_le_card_of_galois_labels p ω a := mem_weight_submodule_iff.1 (weighted_membership_iff.1 h) a ha
  have h2 : finrank_adjoin_le_card_of_galois_labels p ω₂ a < γ' := mem_weighted_submodule_iff_support.1 (weight_filtration_preserved h₂ y h') a ha
  have h3 : finrank_adjoin_le_card_of_galois_labels p ω a ≤ finrank_adjoin_le_card_of_galois_labels p ω₁ a + finrank_adjoin_le_card_of_galois_labels p ω₂ a := (adjoint_bound_mono hω a).trans_eq (weight_add_1 ω₁ ω₂ a)
  linarith

variable (p) in
def weighted_monomial_index (n : ℕ) (T : Finset ι) (v : RelationTerm dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep v.1.1)) else 0

omit [Fintype ι] in
theorem weight_mul_prime_eq {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : Mat_100 dep) :
    (Finsupp.weight (weighted_monomial_index p n T) a : ℝ) * p = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a * (p : ℝ) ^ n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [adjoint_degree_zero]
  | add a b ha hb => rw [map_add, support_partial_degree_add, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp : (p : ℝ) ≠ 0 := finite_place_prime_pos.ne'
    rw [Finsupp.weight_single, weight_single_1, weighted_monomial_index, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, exists_monic_division_degree_bound, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp

variable (p dep K) in
def witt_coefficient_filtration (n : ℕ) (T : Finset ι) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) := MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => (weighted_monomial_index p n T v : ℤ)

variable (dep K) in
def witt_complexity_filtration (n : ℕ) (T : Finset ι) (y : WittCoordinateLift p ι K) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F x := ((MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)).F x).comap (trdeg_of_independent_coordinate_polynomials dep K y : Pol_101 K dep →+* Pol_101 K dep).toAddMonoidHom
  one := by simpa using (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem universal_witt_coeff (l : ι) {j : ℕ} (hj : j < dep l) :
    (exists_universal_support_polynomial p dep K l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm dep) :=
  dite_eq_left hj

omit [Fact p.Prime] [Fintype ι] in
private theorem cast_weighted_monomial_index (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (weighted_monomial_index p n T (⟨(l, j), hj⟩ : RelationTerm dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [weighted_monomial_index, hl, pow_add, mul_comm]
  · simp [weighted_monomial_index, hl]

theorem witt_coeff_universal_support {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (exists_universal_support_polynomial p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [universal_witt_coeff l hj, ← cast_weighted_monomial_index n T l hj]
    exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (fun v => (weighted_monomial_index p n T v : ℤ)) _
  · have h0 : (exists_universal_support_polynomial p dep K l).coeff j = 0 := by simp [exists_universal_support_polynomial, hj]
    rw [h0]
    exact zero_mem _

omit [Fintype ι] [DecidableEq ι] in
private theorem relation_coeff_eq_variable (y : WittCoordinateLift p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    trdeg_of_independent_coordinate_polynomials dep K y ((exists_universal_support_polynomial p dep K l - WittCoordinateLift.map (C : K →+* Pol_101 K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : RelationTerm dep) := by
  have hC : WittVector.map (trdeg_of_independent_coordinate_polynomials dep K y : Pol_101 K dep →+* Pol_101 K dep) (WittCoordinateLift.map (C : K →+* Pol_101 K dep) y l) =
      WittCoordinateLift.map (C : K →+* Pol_101 K dep) y l := by
    ext1 i
    simp only [WittCoordinateLift.map, WittVector.map_coeff]
    exact (trdeg_of_independent_coordinate_polynomials dep K y).commutes _
  have hu : WittVector.truncate (dep l) (WittVector.map (trdeg_of_independent_coordinate_polynomials dep K y : Pol_101 K dep →+* Pol_101 K dep) (exists_universal_support_polynomial p dep K l)) =
      WittVector.truncate (dep l) (WittCoordinateLift.map (C : K →+* Pol_101 K dep) y l + exists_universal_support_polynomial p dep K l) :=
    truncate_eval_universal_witt (WittCoordinateLift.map (C : K →+* Pol_101 K dep) y + exists_universal_support_polynomial p dep K) l
  have trace_bound_of_entry_bounds : WittVector.truncate (dep l) (WittVector.map (trdeg_of_independent_coordinate_polynomials dep K y : Pol_101 K dep →+* Pol_101 K dep)
      (exists_universal_support_polynomial p dep K l - WittCoordinateLift.map (C : K →+* Pol_101 K dep) y l)) = WittVector.truncate (dep l) (exists_universal_support_polynomial p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) trace_bound_of_entry_bounds
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, universal_witt_coeff l hj] at hj'
  exact hj'

theorem witt_coordinate_difference {n : ℕ} (T : Finset ι) (y : WittCoordinateLift p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (exists_universal_support_polynomial p dep K l - WittCoordinateLift.map (C : K →+* Pol_101 K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(weighted_monomial_index p n T (⟨(l, j), hj⟩ : RelationTerm dep) : ℤ) := by
    rw [cast_weighted_monomial_index]
    split_ifs <;> ring
  have hX := MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration (R := K) (fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change trdeg_of_independent_coordinate_polynomials dep K y _ ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm dep => -(weighted_monomial_index p n T v : ℤ)).F _
  rw [relation_coeff_eq_variable y l hj]
  exact hX

omit [Fact p.Prime] in
private theorem sum_prime_powers_eq_refinement (g : ι → ℤ) (a : Mat_100 dep) :
    Finsupp.weight (fun v : RelationTerm dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (exists_ring_maps_with_nilpotent_images p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [compatible_level_operator_bound]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [refinement_add]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [relation_weight_single, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [relation_weight_single, ite_eq_right hl.symm]; simp
    · simp

theorem witt_eval_mem_filtration {S : Type} [CommRing S] [Algebra K S] (Φ : MultivariatePolynomial_2.Mri_100 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : WittCoordinateLift p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (exists_ring_maps_with_nilpotent_images p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  refine Φ.aeval_mem_complexity_filtration hm hK (fun v : RelationTerm dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [sum_prime_powers_eq_refinement]
  exact hQ a ha
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem projective_space_module_finite (N : ℝ) : Module.Finite K (uniform_projective_property p dep K N) := by
  have hfin : {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N}.Finite :=
    (finite_bounded_adjoint_span (p := p) N).subset fun a (ha : finrank_adjoin_le_card_of_galois_labels p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a : Mat_100 dep | finrank_adjoin_le_card_of_galois_labels p 1 a < N})

instance (N : ℝ) : Module.Finite K (uniform_projective_property p dep K N) := projective_space_module_finite N

variable (p dep K) in
def homogeneous_dehomogenization_bound (N : ℝ) (b : Submodule K (height_parameter_space p dep K N)) : Submodule K (Pol_101 K dep) :=
  b.dualCoannihilator.map (uniform_projective_property p dep K N).subtype

theorem polynomial_submodule_eq_inf (M : Submodule K (Pol_101 K dep)) : homogeneous_dehomogenization_bound p dep K N (exists_bounded_integral_polynomial p dep K N M) = M ⊓ uniform_projective_property p dep K N := by
  rw [homogeneous_dehomogenization_bound, exists_bounded_integral_polynomial, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem dehomogenization_inf (a b : Submodule K (height_parameter_space p dep K N)) : homogeneous_dehomogenization_bound p dep K N (a ⊔ b) = homogeneous_dehomogenization_bound p dep K N a ⊓ homogeneous_dehomogenization_bound p dep K N b := by
  rw [homogeneous_dehomogenization_bound, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (uniform_projective_property p dep K N).injective_subtype]
  rfl

private theorem dual_coannihilator_inf {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem dehomogenization_sup (a b : Submodule K (height_parameter_space p dep K N)) : homogeneous_dehomogenization_bound p dep K N (a ⊓ b) = homogeneous_dehomogenization_bound p dep K N a ⊔ homogeneous_dehomogenization_bound p dep K N b := by
  rw [homogeneous_dehomogenization_bound, dual_coannihilator_inf, Submodule.map_sup]
  rfl
theorem dehomogenization_bound_antitone {a b : Submodule K (height_parameter_space p dep K N)} : a ≤ b ↔ homogeneous_dehomogenization_bound p dep K N b ≤ homogeneous_dehomogenization_bound p dep K N a := by
  rw [homogeneous_dehomogenization_bound, homogeneous_dehomogenization_bound, Submodule.map_le_map_iff_of_injective (uniform_projective_property p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem finite_dehomogenization (b : Submodule K (height_parameter_space p dep K N)) : Module.Finite K (homogeneous_dehomogenization_bound p dep K N b) :=
  Module.Finite.map _ _

private theorem finrank_add_dehomogenization (b : Submodule K (height_parameter_space p dep K N)) :
    Module.finrank K b + Module.finrank K (homogeneous_dehomogenization_bound p dep K N b) = Module.finrank K (uniform_projective_property p dep K N) := by
  rw [homogeneous_dehomogenization_bound, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem finrank_add_le_finrank_sup {a b : Submodule K (height_parameter_space p dep K N)} {M : Submodule K (Pol_101 K dep)} (hb : M ≤ homogeneous_dehomogenization_bound p dep K N b)
    (ha : Disjoint M (homogeneous_dehomogenization_bound p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := finite_dehomogenization b
  have := finite_dehomogenization (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ homogeneous_dehomogenization_bound p dep K N (a ⊔ b) ≤ homogeneous_dehomogenization_bound p dep K N b := sup_le hb (dehomogenization_bound_antitone.1 le_sup_right)
  have hdis : M ⊓ homogeneous_dehomogenization_bound p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (dehomogenization_bound_antitone.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (homogeneous_dehomogenization_bound p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_add_dehomogenization b
  have h4 := finrank_add_dehomogenization (a ⊔ b)
  omega

private theorem mem_weighted_space_iff_degree [DecidableEq ι] (γ : ℝ) : ∃ (w : RelationTerm dep → ℕ) (s : ℕ),
    ∀ Q : Pol_101 K dep, Q ∈ weighted_polynomial_space p dep K 1 γ ↔ MultivariatePolynomial_2.le_support_weight w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have bounded_field_representation_one : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨weighted_monomial_index p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := weight_mul_prime_eq (p := p) hn Finset.univ a
  rw [bounded_field_representation_one] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ finite_place_prime_pos, hw,
    mul_lt_mul_iff_left₀ (pow_pos finite_place_prime_pos n)]
  rfl

theorem mem_weight_filtration_of_mul_1 [DecidableEq ι] {y : WittCoordinateLift p ι K} {F Q : Pol_101 K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ weight_filtration_submodule dep K y 1 γ) : Q ∈ weight_filtration_submodule dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := mem_weighted_space_iff_degree (p := p) (dep := dep) (K := K) γ
  rw [weighted_membership_iff, hw] at h ⊢
  rw [map_mul] at h
  refine h.cancel_nonzero_differentiable_factor ?_
  have hc : constantCoeff (trdeg_of_independent_coordinate_polynomials dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, coeff_eq_eval_derivative, degree_zero_1, Module.End.one_apply]
  rwa [hc]
end field

end Ari_102.Pri_101.PolynomialElimination_2
