import P.ModelLiftingPrinciples_M91906

noncomputable section

namespace w_arith.Hyperbolic_1.Log_1.PolynomialLinearIndependence

theorem vector_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem derivation_determinant_sum {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    conjugate_dual_list_criterion l y B = ∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * row_100 B p.2) := by
  simp only [conjugate_dual_list_criterion, Fintype.sum_prod_type]

theorem norm_sq_eq_sum_product_entries {r N Q : ℕ} (y : Fin N → ℂ) (B : Fin r → Fin Q → ℂ) :
    exists_bounded_radical_certificate y * exists_bounded_radical_certificate (row_100 B) = ∑ p : Fin N × (Fin r → Fin Q), ‖y p.1 * row_100 B p.2‖ ^ 2 := by
  simp only [exists_bounded_radical_certificate, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem determinant_product_bound {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    ‖conjugate_dual_list_criterion l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ ^ 2) * (exists_bounded_radical_certificate y * exists_bounded_radical_certificate (row_100 B)) := by
  rw [derivation_determinant_sum, norm_sq_eq_sum_product_entries]
  calc ‖∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * row_100 B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ * ‖y p.1 * row_100 B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem linear_independent_of_coefficient_det_ne_zero (hG : PrimeFamilyEstimates) {r Q : ℕ} {B : Fin r → Space_1 Q}
    {α : Fin r → Fin Q} (h : row_100 B α ≠ 0) : LinearIndependent ℂ B := by
  obtain ⟨hfac, hli, -⟩ := (hG Q r).1 B
  refine hli.1 ?_
  have hpos : 0 < exists_bounded_radical_certificate (row_100 B) :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h) 2)
      (Finset.single_le_sum (f := fun β => ‖row_100 B β‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ α))
  rw [← hfac] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

theorem linear_independent_of_minor_ne_zero_1 (hG : PrimeFamilyEstimates) {r N Q : ℕ}
    {c : Fin N → (Fin r → Fin Q) → ℂ} {y : Space_1 N} {B : Fin r → Space_1 Q}
    (h : conjugate_dual_list_criterion c y B ≠ 0) : LinearIndependent ℂ B := by
  by_contra hind
  have hz : ∀ α, row_100 B α = 0 := fun α =>
    by_contra fun hα => hind (linear_independent_of_coefficient_det_ne_zero hG hα)
  exact h (by simp [conjugate_dual_list_criterion, hz])

theorem exists_uniform_frame_bound (hG : PrimeFamilyEstimates) {n M Q : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℝ) :
    ∃ B' : ℝ, ∀ (y : Space_1 (M + 1)) (exists_complementary_rank_minor : Fin (n + 1) → Space_1 Q) (v : Space_1 (n + 1)) (z : ℂ),
      v 0 = 1 → (∀ i, conjugate_dual_list_criterion (c i) y exists_complementary_rank_minor = v i * z) →
      (∀ a α, ‖y a * row_100 exists_complementary_rank_minor α‖ ^ 2 ≤ B a α * exists_bounded_radical_certificate fun i => v i * z) →
      exists_bounded_radical_certificate y * sum_100 exists_complementary_rank_minor ≤ B' * (‖conjugate_dual_list_criterion (c 0) y exists_complementary_rank_minor‖ ^ 2 * exists_bounded_radical_certificate v) ∧
        ‖conjugate_dual_list_criterion (c 0) y exists_complementary_rank_minor‖ ^ 2 * exists_bounded_radical_certificate v ≤ B' * (exists_bounded_radical_certificate y * sum_100 exists_complementary_rank_minor) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y exists_complementary_rank_minor v z height_cons_one_le_sum hc hB
  obtain ⟨hfac, -, -⟩ := (hG Q (n + 1)).1 exists_complementary_rank_minor
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : conjugate_dual_list_criterion (c 0) y exists_complementary_rank_minor = z := by rw [hc 0, height_cons_one_le_sum, one_mul]
  have h_loc_12225 : exists_bounded_radical_certificate (fun i => v i * z) = ‖z‖ ^ 2 * exists_bounded_radical_certificate v := by
    simp only [exists_bounded_radical_certificate, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : exists_bounded_radical_certificate y * exists_bounded_radical_certificate (row_100 exists_complementary_rank_minor) = ((n + 1).factorial : ℝ) * (exists_bounded_radical_certificate y * sum_100 exists_complementary_rank_minor) := by
    rw [← hfac]; ring
  have hy := vector_bound_nonneg y
  have h_loc_3952 : 0 ≤ sum_100 exists_complementary_rank_minor := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [vector_bound_nonneg (row_100 exists_complementary_rank_minor)]
  have hX : 0 ≤ ‖z‖ ^ 2 * exists_bounded_radical_certificate v := mul_nonneg (by positivity) (vector_bound_nonneg v)
  rw [hz]
  constructor
  · have h1 : exists_bounded_radical_certificate y * exists_bounded_radical_certificate (row_100 exists_complementary_rank_minor) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|) * (‖z‖ ^ 2 * exists_bounded_radical_certificate v) := by
      rw [norm_sq_eq_sum_product_entries, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [h_loc_12225]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc exists_bounded_radical_certificate y * sum_100 exists_complementary_rank_minor ≤ ((n + 1).factorial : ℝ) * (exists_bounded_radical_certificate y * sum_100 exists_complementary_rank_minor) :=
          le_mul_of_one_le_left (mul_nonneg hy h_loc_3952) hK
      _ = exists_bounded_radical_certificate y * exists_bounded_radical_certificate (row_100 exists_complementary_rank_minor) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : exists_bounded_radical_certificate (fun i => v i * z) = ∑ i, ‖conjugate_dual_list_criterion (c i) y exists_complementary_rank_minor‖ ^ 2 := by simp only [exists_bounded_radical_certificate, hc]
    have h2 : ‖z‖ ^ 2 * exists_bounded_radical_certificate v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
          (exists_bounded_radical_certificate y * exists_bounded_radical_certificate (row_100 exists_complementary_rank_minor)) := by
      rw [← h_loc_12225, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => determinant_product_bound (c i) y exists_complementary_rank_minor
    calc ‖z‖ ^ 2 * exists_bounded_radical_certificate v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
            ((n + 1).factorial : ℝ)) * (exists_bounded_radical_certificate y * sum_100 exists_complementary_rank_minor) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy h_loc_3952)

theorem exists_coordinates_of_mem_span {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (y : Space_1 N) {ι : Type} (B : ι → Space_1 N) (hB : ∀ a, ∃ c, coordinate_representation_binop σ y c = B a) {V : Space_1 N}
    (hV : V ∈ Submodule.span ℂ (Set.range B)) : ∃ c, coordinate_representation_binop σ y c = V := by
  induction hV using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hB a
  | zero => exact ⟨0, funext fun l => by simp [coordinate_representation_binop]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hx'
    exact ⟨c + c', funext fun l => by simp [coordinate_representation_binop, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, funext fun l => by simp [coordinate_representation_binop, Finset.mul_sum, mul_assoc]⟩

end w_arith.Hyperbolic_1.Log_1.PolynomialLinearIndependence
