import P.FiltrationSplitIff_M01579
import P.TrdegOfIndependentCoordinatePolynomial_M92900

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.C
open SiegelGeometry SiegelGeometry.holds_for_admissible_forms SiegelGeometry.Count_1 SiegelGeometry.Count_1.is_dependent_over_set Matrix MvPolynomial Filter Topology
variable {g : ℕ}

def ideal_tuple_condition (n : ℕ) (A : invariant_forms_submodule g → Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (right_index_finset g) ℂ, P.totalDegree ≤ n ∧ ∀ z, A z i j = eval z P

theorem ideal_tuple_condition.algebraic_relation_of_cofinite_specializations (n : ℕ) (A : Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ) : ideal_tuple_condition n fun _ : invariant_forms_submodule g => A := fun i j => ⟨C (A i j), by simp, by simp⟩

theorem ideal_tuple_condition.fg_adjoin_and_is_transcendence_basis {n : ℕ} {A B : invariant_forms_submodule g → Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ} (h : ideal_tuple_condition n A) (h' : ideal_tuple_condition n B) : ideal_tuple_condition n fun z => A z - B z :=
  fun i j => by
    obtain ⟨P, a, b⟩ := h i j
    obtain ⟨Q, c, d⟩ := h' i j
    exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le a c), fun z => by simp [b, d]⟩

theorem ideal_tuple_condition.mul {n m : ℕ} {A B : invariant_forms_submodule g → Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ} (h : ideal_tuple_condition n A) (h' : ideal_tuple_condition m B) :
    ideal_tuple_condition (n + m) fun z => A z * B z := fun i j => by
  choose P a b using h i
  choose Q c d using fun k => h' k j
  exact ⟨∑ k, P k * Q k, totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (add_le_add (a k) (c k)),
    fun z => by simp [Matrix.mul_apply, b, d]⟩

theorem differentiable_period_block_projection : ideal_tuple_condition 1 fun z : invariant_forms_submodule g => period_block_projection (sym z) := by
  rintro (i | i) (j | j)
  exacts [⟨C ((1 : WittCoordinateLift g) i j), by simp, by simp [period_block_projection]⟩, ⟨-X (exists_common_coordinate_indexing i j), by simp, by simp [period_block_projection, sym_apply_2]⟩,
    ⟨0, by simp, by simp [period_block_projection]⟩, ⟨0, by simp, by simp [period_block_projection]⟩]

theorem ideal_tuple_condition.prime_power_modulus_comparison {A Y B : invariant_forms_submodule g → Matrix (two_mul_I_ne_zero g) (two_mul_I_ne_zero g) ℂ} (h1 : ideal_tuple_condition 1 A) (h2 : ideal_tuple_condition 2 Y) (h3 : ideal_tuple_condition 1 B) (k : two_mul_I_ne_zero g × two_mul_I_ne_zero g) :
    ∃ c : genus_index g → MvPolynomial (right_index_finset g) ℂ, (∀ e, (c e).totalDegree ≤ 4) ∧
      ∀ d z, (A z * congruent_twisted_action_condition d (Y z) * B z) k.1 k.2 = ∑ e, d e * eval z (c e) := by
  choose P a b using h1
  choose Q c d using h2
  choose R e f using h3
  refine ⟨fun u => P k.1 u.1.1 * Q u.2.1 u.2.2 * R u.1.2 k.2, fun u => (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (a _ _) (c _ _))) (e _ _)), fun w z => ?_⟩
  have : ∀ i j, congruent_twisted_action_condition w (Y z) i j = ∑ q : two_mul_I_ne_zero g × two_mul_I_ne_zero g, w ((i, j), q) * Y z q.1 q.2 := fun _ _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, this, Finset.mul_sum, Finset.sum_mul, map_mul, ← b, ← d, ← f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem completion_limit_of_lie_relations : ∃ c : genus_index g ⊕ genus_index g ⊕ genus_index g → genus_index g → MvPolynomial (right_index_finset g) ℂ, (∀ l e, (c l e).totalDegree ≤ 4) ∧
    ∀ d z, (∀ l, ∑ e, d e * eval z (c l e) = 0) ↔ preserves_product_and_polynomial (congruent_twisted_action_condition d) (period_block_projection (sym z)) := by
  have a1 := differentiable_period_block_projection (g := g)
  have a2 := (ideal_tuple_condition.algebraic_relation_of_cofinite_specializations 1 1).fg_adjoin_and_is_transcendence_basis a1
  choose local_pair_relation d0 h0 using fun k : genus_index g => a1.prime_power_modulus_comparison ((ideal_tuple_condition.algebraic_relation_of_cofinite_specializations 2 (single k.1.1 k.1.2 1)).fg_adjoin_and_is_transcendence_basis
    ((a1.mul (ideal_tuple_condition.algebraic_relation_of_cofinite_specializations 0 (single k.1.1 k.1.2 1))).mul a2)) a2 k.2
  choose maximal_valuation_difference d1 h1 using fun k : genus_index g => a1.prime_power_modulus_comparison ((a2.mul (ideal_tuple_condition.algebraic_relation_of_cofinite_specializations 0 (single k.1.1 k.1.2 1))).mul a1) (ideal_tuple_condition.algebraic_relation_of_cofinite_specializations 1 1) k.2
  choose has_prescribed_valuation_weights_1 d2 h2 using fun k : genus_index g => (ideal_tuple_condition.algebraic_relation_of_cofinite_specializations 1 1).prime_power_modulus_comparison ((a2.mul (ideal_tuple_condition.algebraic_relation_of_cofinite_specializations 0 (single k.1.1 k.1.2 1))).mul a1) a2 k.2
  refine ⟨Sum.elim local_pair_relation (Sum.elim maximal_valuation_difference has_prescribed_valuation_weights_1), by rintro (l | l | l); exacts [d0 l, d1 l, d2 l], fun d z => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0, ← h1, ← h2, Matrix.mul_one, Matrix.one_mul]
  rw [off_diagonal_corner_vanishing _ _ (period_projection_mul _ _)]
  generalize period_block_projection (sym z) = U
  refine ⟨fun h => transfer_of_finite_expansion _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q =>
    ⟨Matrix.ext fun i j => h.1 (q, i, j), Matrix.ext fun i j => h.2.1 (q, i, j), Matrix.ext fun i j => h.2.2 (q, i, j)⟩,
    fun h => ⟨fun k => congrFun₂ (h _).1 _ _, fun k => congrFun₂ (h _).2.1 _ _, fun k => congrFun₂ (h _).2.2 _ _⟩⟩
  · rw [show Y + Y' - U * (Y + Y') * (1 - U) = (Y - U * Y * (1 - U)) + (Y' - U * Y' * (1 - U)) by noncomm_ring]
    simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero, and_self]

end PolynomialMatrix_4.C
