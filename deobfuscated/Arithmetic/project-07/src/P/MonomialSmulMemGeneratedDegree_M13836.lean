module

public import P.PolynomialAtlasHypotheses_M31764
public import P.ArithmeticFunctionFamilyOfIntertwining_M61352

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (preserves_product_and_polynomial p) A]

variable (p j A) in
def GeneratedDegreeBound (w : B → ℤ) : AddSubmonoid (PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → A) where
  carrier := {F | ∃ co : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ A, (∀ I ∈ co.support, ∀ β, (PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = complex_coordinate_components co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [PolynomialElimination_2.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨homogeneous_coeff_of_weighted_homogeneous, hw', hF'⟩
    refine ⟨co + homogeneous_coeff_of_weighted_homogeneous, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem monomial_smul_mem_generated_degree {w : B → ℤ} {I : PolynomialElimination_2.Mat_100 (relation_term_degree j)} (hI : ∀ β, (PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I β : ℤ) = w β) (a : A) :
    (fun ξ => PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ξ (MvPolynomial.monomial I 1) • a) ∈ GeneratedDegreeBound p j A w := by
  refine ⟨Finsupp.single I a, fun J blo_104 => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset blo_104)]
  · rw [complex_coordinate_components, PolynomialElimination_2.val, Finsupp.sum_single_index (by exact smul_zero _)]

theorem one_mem_generated_degree : 1 ∈ GeneratedDegreeBound p j A 0 := by
  have := monomial_smul_mem_generated_degree (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [PolynomialElimination_2.exists_ring_maps_with_nilpotent_images]) (1 : A)
  simpa [Pi.one_def] using this

theorem mul_mem_generated_degree {w w' : B → ℤ} {F F' : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → A} (h : F ∈ GeneratedDegreeBound p j A w) (h' : F' ∈ GeneratedDegreeBound p j A w') :
    F * F' ∈ GeneratedDegreeBound p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨homogeneous_coeff_of_weighted_homogeneous, hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ homogeneous_coeff_of_weighted_homogeneous.support,
      fun ξ => PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * homogeneous_coeff_of_weighted_homogeneous J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', PolynomialElimination_2.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J blo_104 => monomial_smul_mem_generated_degree (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J blo_104, PolynomialElimination_2.exists_ring_maps_with_nilpotent_images, map_add, Nat.cast_add]
  rfl

theorem generated_degree_bound_list_prod {w : B → B → ℤ} {F : B → PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p) → A} (h : ∀ β, F β ∈ GeneratedDegreeBound p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ GeneratedDegreeBound p j A (l.map w).sum := by
  induction l with
  | nil => exact one_mem_generated_degree
  | cons β l ih => exact mul_mem_generated_degree (h β) ih
end Algebra

def indexed_relation_term (β : B) (i : Fin (j β + 1)) : PolynomialElimination_2.RelationTerm (relation_term_degree j) := ⟨(β, i), i.2⟩

variable (p) in
def relation_exponent_vector (β : B) (I : Fin (j β + 1) →₀ ℕ) : PolynomialElimination_2.Mat_100 (relation_term_degree j) :=
  ∑ i, Finsupp.single (indexed_relation_term β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem eval_block_monomial (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ξ (MvPolynomial.monomial (relation_exponent_vector p β I) 1) = witt_coordinate_coefficient (ξ β) I := by
  rw [relation_exponent_vector, MvPolynomial.monomial_sum_one, map_prod, witt_coordinate_coefficient]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, PolynomialElimination_2.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem block_monomial_weight (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p (relation_exponent_vector p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p (Finsupp.single (indexed_relation_term β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [PolynomialElimination_2.exists_ring_maps_with_nilpotent_images, relation_exponent_vector, map_sum]
  simp only [← PolynomialElimination_2.exists_ring_maps_with_nilpotent_images.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

theorem _root_.Ari_102.Pri_101.GradedWittAction.frame_conjugation_bound {M : Fin_101.{0} (preserves_product_and_polynomial p)} {β : B} {N : Sig_100 M} {D : ℕ}
    {f : WittVector p (preserves_product_and_polynomial p) → Moc_101 M} {co : (Fin (j β + 1) →₀ ℕ) → Moc_101 M} (h : GradedWittAction N D f co) (a b : ℤ) :
    (fun ξ => N.thi_100 p D a * f (ξ β) * N.thi_100 p D b) ∈ GeneratedDegreeBound p j (Moc_101 M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← eval_block_monomial]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => monomial_smul_mem_generated_degree (fun β' => ?_) _
  rw [block_monomial_weight, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end Ari_102.Pri_101.prime_power_bound_condition
