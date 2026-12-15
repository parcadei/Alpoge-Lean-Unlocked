module
public import P.ExistsNonzeroWeightedPolynomial_M28689

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialCoefficients
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem polynomial_threshold_ideal_mono {c c' : ℝ} (h : c ≤ c') (Q : Pol_101 K dep) : polynomial_threshold_ideal p c Q ≤ polynomial_threshold_ideal p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem derivation_of_witt_relations {c : ℝ} {I : Mat_100 dep} (h : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c) (Q : Pol_101 K dep) : D p K I Q ∈ polynomial_threshold_ideal p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem adjoint_degree_zero (ω : ι → ℝ) : finrank_adjoin_le_card_of_galois_labels p ω (0 : Mat_100 dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weight_single_1 (v : RelationTerm dep) (k : ℕ) : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v k) = k * exists_monic_division_degree_bound p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem mem_residue_set_of_plane_le {c : ℝ} (h : 0 ≤ c) (Q : Pol_101 K dep) : Q ∈ polynomial_threshold_ideal p c Q := by
  have h0 : D p K (0 : Mat_100 dep) Q ∈ polynomial_threshold_ideal p c Q := derivation_of_witt_relations (by rw [adjoint_degree_zero]; exact h) Q
  rwa [degree_zero_1] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem unit_weight_nonneg (a : Mat_100 dep) : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := degree_nonneg_of_effective (fun _ => zero_le_one) a

theorem adjoin_weight_add {I J L : Mat_100 dep} (h : exists_ring_maps_with_nilpotent_images p L = exists_ring_maps_with_nilpotent_images p I + exists_ring_maps_with_nilpotent_images p J) : finrank_adjoin_le_card_of_galois_labels p 1 L = finrank_adjoin_le_card_of_galois_labels p 1 I + finrank_adjoin_le_card_of_galois_labels p 1 J := by
  rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem threshold_ideal_mul (I J : Mat_100 dep) (Q : Pol_101 K dep) : D p K I (D p K J Q) ∈ polynomial_threshold_ideal p (finrank_adjoin_le_card_of_galois_labels p 1 J + finrank_adjoin_le_card_of_galois_labels p 1 I) Q := by
  rw [← Module.End.mul_apply, adjoint_basis_mul_expansion, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (derivation_of_witt_relations (by rw [adjoin_weight_add hL, add_comm]) Q)

theorem mem_threshold_ideal_add_weight {c : ℝ} {Q R : Pol_101 K dep} (h : R ∈ polynomial_threshold_ideal p c Q) (I : Mat_100 dep) :
    D p K I R ∈ polynomial_threshold_ideal p (c + finrank_adjoin_le_card_of_galois_labels p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, blo_104, rfl⟩ := hx
    exact polynomial_threshold_ideal_mono (by linarith) Q (threshold_ideal_mul I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, derivative_mul_antidiagonal]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (polynomial_threshold_ideal_mono ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, support_partial_degree_add]
    linarith [unit_weight_nonneg (p := p) q.1]

theorem threshold_ideal_pow (I : Mat_100 dep) (k : ℕ) (Q : Pol_101 K dep) : (D p K I ^ k) Q ∈ polynomial_threshold_ideal p (k * finrank_adjoin_le_card_of_galois_labels p 1 I) Q := by
  induction k with
  | zero => simpa using mem_residue_set_of_plane_le le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact mem_threshold_ideal_add_weight ih I

theorem weighted_subspace_shift (I : Mat_100 dep) (k : ℕ) {Q : Pol_101 K dep} {γ : ℝ} (h : Q ∈ weighted_polynomial_subspace p dep K 1 γ) :
    (D p K I ^ k) Q ∈ weighted_polynomial_subspace p dep K 1 (γ - k * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact derivative_mem_weighted_subspace I ih

omit [Fintype ι] [DecidableEq ι] in
theorem weight_nonneg_of_mem_ne_zero {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ weighted_polynomial_subspace p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← mem_weighted_polynomial_subspace_iff.1 h a ha]
  exact unit_weight_nonneg a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_weighted_subspace_1 (ω : ι → ℝ) (a : Mat_100 dep) (c : K) : monomial a c ∈ weighted_polynomial_subspace p dep K ω (finrank_adjoin_le_card_of_galois_labels p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

section eventually_filtration_succ_eq
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : Pol_101 K dep →ₗ[K] Pol_101 K dep :=
  weightedHomogeneousComponent (fun v : RelationTerm dep => (1 : ι → ℝ) v.1.1 * exists_monic_division_degree_bound p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem is_weighted_homogeneous_of_mem {Q : Pol_101 K dep} {γ : ℝ} (h : Q ∈ weighted_polynomial_subspace p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : RelationTerm dep => (1 : ι → ℝ) v.1.1 * exists_monic_division_degree_bound p v) Q γ :=
  fun a ha => mem_weighted_polynomial_subspace_iff.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem comp_eq_self_of_mem {Q : Pol_101 K dep} {γ : ℝ} (h : Q ∈ weighted_polynomial_subspace p dep K 1 γ) : comp p dep K γ Q = Q :=
  (is_weighted_homogeneous_of_mem h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem component_eq_zero_of_ne {Q : Pol_101 K dep} {γ δ : ℝ} (h : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (hδ : δ ≠ γ) : comp p dep K δ Q = 0 :=
  (is_weighted_homogeneous_of_mem h).weightedHomogeneousComponent_ne δ hδ

theorem exists_bounded_weight_representative {c γ δ : ℝ} {Q R : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_subspace p dep K 1 γ) (h : R ∈ polynomial_threshold_ideal p c Q) (B : Pol_101 K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : Mat_100 dep, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c ∧ ∃ A ∈ weight_filtration_1 p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := derivative_mem_weighted_subspace I hQ
      have hx := mul_mem_filtration_add hD (monomial_mem_weighted_subspace_1 1 a b)
      by_cases hδ : δ = γ - finrank_adjoin_le_card_of_galois_labels p 1 I + finrank_adjoin_le_card_of_galois_labels p 1 a
      · rw [← hδ] at hx
        rw [comp_eq_self_of_mem hx]
        refine Submodule.subset_span ⟨I, hI, _, mem_iff_support_weight_le.2 fun a' ha' => ?_, rfl⟩
        linarith [mem_weighted_polynomial_subspace_iff.1 (monomial_mem_weighted_subspace_1 (p := p) 1 a b) a' ha', weight_nonneg_of_mem_ne_zero h0 hD]
      · rw [component_eq_zero_of_ne hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end eventually_filtration_succ_eq

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialCoefficients
