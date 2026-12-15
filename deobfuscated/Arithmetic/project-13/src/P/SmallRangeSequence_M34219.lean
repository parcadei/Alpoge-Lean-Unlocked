import P.DegreeBudgetBounds_M11819

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private theorem auxiliary_degree_bounds_1 {n N t T c extend_rational_matrix_algebra : ℕ} (hT : 2 ≤ T) (h_loc_5200 : extend_rational_matrix_algebra ≤ T)
    (hc : (t + 1) * (4 * (n + 1) * (n * N + 1) * T + n * N + N + 1) ≤ c) :
    2 * ((n * N + 1) * extend_rational_matrix_algebra + 1) ≤ c ∧ n * extend_rational_matrix_algebra * N ≤ (n * N + 1) * extend_rational_matrix_algebra + 1 ∧
    2 * ((n * N + 1) * extend_rational_matrix_algebra + 1) + n * N * (2 * ((n * N + 1) * extend_rational_matrix_algebra + 1)) + (n * N + 1) * T ≤
        2 * c ^ 2 ∧
    (n * N + 1) * T + (n * extend_rational_matrix_algebra + n * (2 * ((n * N + 1) * extend_rational_matrix_algebra + 1) - 1)) * N ≤ 2 * c ^ 2 ∧
    n * (2 * ((n * N + 1) * extend_rational_matrix_algebra + 1)) + n * extend_rational_matrix_algebra ≤ c ∧ (n * N + 1) * T ≤ c ∧
        (n * N + 1) * T * t ≤ c := by
  have e1 : n * extend_rational_matrix_algebra * N = n * N * extend_rational_matrix_algebra := by ring
  have e2 : (n * extend_rational_matrix_algebra + n * (2 * ((n * N + 1) * extend_rational_matrix_algebra + 1) - 1)) * N ≤
      n * N * (extend_rational_matrix_algebra + 2 * ((n * N + 1) * extend_rational_matrix_algebra + 1)) := by
    generalize 2 * ((n * N + 1) * extend_rational_matrix_algebra + 1) = x
    have h1 : n * (x - 1) ≤ n * x := Nat.mul_le_mul_left n (Nat.sub_le x 1)
    calc (n * extend_rational_matrix_algebra + n * (x - 1)) * N ≤ (n * extend_rational_matrix_algebra + n * x) * N := Nat.mul_le_mul_right _ (by omega)
      _ = n * N * (extend_rational_matrix_algebra + x) := by ring
  have spe_100 : 4 * (n + 1) * (n * N + 1) * T =
      n * (4 * ((n * N + 1) * T)) + 4 * ((n * N + 1) * T) := by ring
  rw [e1]
  rw [spe_100] at hc
  refine (fun h => ?_) e2
  clear e2
  generalize n * N = u at hc h ⊢
  have hB : u * extend_rational_matrix_algebra + extend_rational_matrix_algebra = (u + 1) * extend_rational_matrix_algebra := by ring
  have hb : (u + 1) * extend_rational_matrix_algebra ≤ (u + 1) * T := Nat.mul_le_mul_left _ h_loc_5200
  have hX : T ≤ (u + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : u + 1 ≤ (u + 1) * T := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : 2 * (u + 1) ≤ (u + 1) * T := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hT
  have h_le_7130 : n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1 ≤ c :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hc
  have hc1 : u + 1 ≤ c := by omega
  have nor_101 : 2 * ((u + 1) * extend_rational_matrix_algebra + 1) + T ≤ c := by omega
  have hcc : c * c ≤ 2 * c ^ 2 := by rw [sq]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
  · have : 2 * ((u + 1) * extend_rational_matrix_algebra + 1) + u * (2 * ((u + 1) * extend_rational_matrix_algebra + 1)) + (u + 1) * T =
        (u + 1) * (2 * ((u + 1) * extend_rational_matrix_algebra + 1) + T) := by ring
    rw [this]
    exact (Nat.mul_le_mul hc1 nor_101).trans hcc
  · have h3 : extend_rational_matrix_algebra + 2 * ((u + 1) * extend_rational_matrix_algebra + 1) ≤ c := by omega
    have h4 := Nat.mul_le_mul_left u h3
    have h5 : u * c + c = (u + 1) * c := by ring
    have abv_100 := Nat.mul_le_mul_right c hc1
    omega
  · have h3 : 2 * ((u + 1) * extend_rational_matrix_algebra + 1) + extend_rational_matrix_algebra ≤ 4 * ((u + 1) * T) := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : n * (2 * ((u + 1) * extend_rational_matrix_algebra + 1)) + n * extend_rational_matrix_algebra = n * (2 * ((u + 1) * extend_rational_matrix_algebra + 1) + extend_rational_matrix_algebra) := by ring
    omega
  · have h3 : (u + 1) * T * t ≤ (t + 1) *
        (n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

open w_arith.V.is_adapted_family.WittBaseChange w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

private def lie_word_functional_of_index_bounds (j : ℕ) : Submodule (padic_matrix_set_transform p) D.Field where
  carrier := {y | ∃ Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α, algebraMap _ D.Field Q =
      algebraMap _ D.Field D.padic_coordinate_data ^ D.auxiliary_substitution_3 * y ∧
    D.relation_term_substitution Q ∈ (D.exp_bound_of_based_comparison j ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.c ^ 2 : ℕ)}
  add_mem' := by
    rintro y y' ⟨Q, hQ, hl⟩ ⟨Q', hQ', hl'⟩
    exact ⟨Q + Q', by rw [map_add, hQ, hQ', mul_add], by rw [map_add]; exact add_mem hl hl'⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro r y ⟨Q, hQ, hl⟩
    refine ⟨r • Q, ?_, by rw [map_smul]; exact Submodule.smul_mem _ r hl⟩
    simp only [Algebra.smul_def, map_mul, hQ, ← IsScalarTower.algebraMap_apply]
    ring

private theorem exp_bound_le_succ (j : ℕ) : D.exp_bound_of_based_comparison j ≤ D.exp_bound_of_based_comparison (j + 1) := by
  simp only [exp_bound_of_based_comparison, weighted_poly_filtration, w_arith.null]
  exact le_sup_left

private theorem exp_bound_triple_le_succ (a : ℕ) : D.exp_bound_of_based_comparison (3 * a) ≤ D.exp_bound_of_based_comparison (3 * (a + 1)) := by
  rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring]
  exact (D.exp_bound_le_succ _).trans ((D.exp_bound_le_succ _).trans (D.exp_bound_le_succ _))

private theorem span_pow_le_span_powers {b : ℝ} (m : ℕ) : D.is_unit_of_specialized_block_matrix b ^ m ≤ D.is_unit_of_specialized_block_matrix (m * b) := by
  induction m with
  | zero => simpa using Submodule.one_le.2 D.polynomial_relation_mem_ideal
  | succ m ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((D.span_nat_cast_mul_le _ _).trans (D.matrix_subspace_mono ?_))
    push_cast
    linarith

private theorem spanning_family_sup_constraint (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    𝒞 a ⊔ D.witt_constraint_polynomials ≤ D.is_unit_of_specialized_block_matrix ((D.N + 1) * D.k : ℕ) := by
  refine sup_le ?_ (D.witt_constraints_le_block.trans (D.matrix_subspace_mono (Nat.cast_le.2 (by nlinarith))))
  cases a with
  | zero => rw [h𝒞.1]; exact bot_le
  | succ a => exact (h𝒞.2.1 a (by omega)).1.trans (D.matrix_subspace_mono (Nat.cast_le.2 (by nlinarith)))

private theorem pairing_budget_le : (D.N + 1) * D.k + D.k ≤ D.eq_pairing_of_step_bounds := by
  unfold eq_pairing_of_step_bounds
  nlinarith

private theorem specialized_block_product_bound (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ}
    (ha : a ≤ D.len) : (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k ≤ D.is_unit_of_specialized_block_matrix D.eq_pairing_of_step_bounds :=
  (mul_le_mul' (D.spanning_family_sup_constraint 𝒞 h𝒞 ha) le_rfl).trans ((D.span_nat_cast_mul_le _ _).trans
    (D.matrix_subspace_mono (by exact_mod_cast D.pairing_budget_le)))

private theorem exists_weighted_polynomial_representation {y : D.Field} (hy : y ∈ D.is_unit_of_specialized_block_matrix D.length_height_power_bound) :
    ∃ Q ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1 ((D.n * D.N + 1) * D.length_height_power_bound : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.padic_coordinate_data ^ D.auxiliary_substitution_3 * y :=
  D.coordinate_transition_compatible hy

private theorem exists_local_analytic_coefficient (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ}
    (ha : a < D.len)
    {q : D.Field} (hq : q ∈ 𝒞 (a + 1) ⊔ D.witt_constraint_polynomials) :
    ∃ (P R : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)) (o v : D.Field),
      (P ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k ∧
          R ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k ∧
        D.eval_padic_coordinates (P - left_coordinate_data p (padic_matrix_set_transform p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) ∧
      o ∈ D.is_unit_of_specialized_block_matrix D.k ∧ v ∈ (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k ∧ q = D.eval_padic_coordinates P * o + v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨P, R, h1, h2, h3, h4, h5⟩ := (h𝒞.2.1 a ha).2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h4
  obtain ⟨o, ho, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy₁
  refine ⟨P, R, o, y₂ + z, ⟨h1, h2, h3, h5⟩, ho, add_mem hy₂ ?_, by ring⟩
  simpa using Submodule.mul_mem_mul (Submodule.mem_sup_right hz)
    (D.matrix_subspace_mono (Nat.cast_nonneg D.k) D.polynomial_relation_mem_ideal)

private theorem extend_boolean_coordinates_pull (F : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) : D.extend_boolean_coordinates_1 (pull p (padic_matrix_set_transform p) D.n .inl F) =
    D.relation_term_substitution F := by
  have h1 : pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (padic_matrix_set_transform p) _ (fun s => exists_universal_support_polynomial p (fun _ : α ⊕ β => D.n) (padic_matrix_set_transform p) (Sum.inl s)) F := rfl
  rw [extend_boolean_coordinates_1, relation_term_substitution, h1, w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_rename_ev]
  simp only [w_arith.V.is_adapted_family.WittBaseChange.map_support_polynomial]
  rfl

private theorem substitution_mem_weight_filtration_2 : D.relation_term_substitution D.padic_coordinate_data ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.N := by
  have : CharP (padic_matrix_set_transform p) p := inferInstance
  rw [← D.extend_boolean_coordinates_pull, D.pull_left_eq_sum_coordinate_data]
  exact (D.cartier_image_condition_1 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 _ _
    (by rw [Pi.one_comp]; exact w_arith.V.is_adapted_family.ArithmeticPolynomials_4.sum_coordinate_of_degree_le
          (β := β) D.cast_index_pos D.denominator_bound_1)

private theorem relation_substitution_mem {ω : (α ⊕ β) ⊕ Bool → ℝ} {b : ℝ} {Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α}
    (hQ : Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) (ω ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) b) :
    D.relation_term_substitution Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω b :=
  (D.cartier_image_condition_1 (fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
    (Sum.inl_injective.comp Sum.inl_injective)).1 ω b Q hQ

private theorem mem_weight_filtration_of_scaled_bound {ι : Type} {ω : ι → ℝ} {t b : ℝ} (ht : 0 ≤ t) (hω : ∀ l, ω l ≤ t)
    {Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n ι} (h : Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b) : Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (b * t) := by
  refine mem_iff_support_weight_le.2 fun m hm => (adjoint_bound_mono (ω' := fun _ => t) hω m).trans ?_
  have e : finrank_adjoin_le_card_of_galois_labels p (fun _ : ι => t) m = finrank_adjoin_le_card_of_galois_labels p 1 m * t := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Pi.one_apply, one_mul,
        nsmul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mem_iff_support_weight_le.1 h m hm) ht

private theorem fin_prod_mem_weight_filtration_mul {ι : Type} (s : Finset ι) (f : ι → AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)) {b : ℝ}
    (h : ∀ i ∈ s, f i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b) : ∏ i ∈ s, f i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_1 (p := p) (K := padic_matrix_set_transform p) (ω := 1)
               (dep := fun _ : α ⊕ β => D.n) le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le
      (mul_mem_weight_filtration_add_2 (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    push_cast
    ring

private theorem nat_cast_le_one_of_nonarchimedean_2 (m : ℕ) : (m : Submodule (padic_matrix_set_transform p) D.Field) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl

private theorem mul_le_add_weight {A B : Submodule (padic_matrix_set_transform p) D.Field} {x y : ℝ} (hA : A ≤ D.is_unit_of_specialized_block_matrix x)
    (hB : B ≤ D.is_unit_of_specialized_block_matrix y) :
    A * B ≤ D.is_unit_of_specialized_block_matrix (x + y) :=
  (mul_le_mul' hA hB).trans (D.span_nat_cast_mul_le x y)

private def SmallRangeSequence (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (a : ℕ) (P : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)) : Prop :=
  ∃ R : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β), P ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k ∧
    R ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k ∧ D.eval_padic_coordinates (P - left_coordinate_data p (padic_matrix_set_transform p) D.n (D.u a) * R) ∈
        (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k

private def indexed_padic_submodule (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (a : ℕ) : Submodule (padic_matrix_set_transform p) D.Field :=
  Submodule.span (padic_matrix_set_transform p) (D.eval_padic_coordinates '' {P | D.SmallRangeSequence 𝒞 a P})

private def indexed_span (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (a j : ℕ) : Submodule (padic_matrix_set_transform p) D.Field :=
  Submodule.span (padic_matrix_set_transform p)
    {y | ∃ P : Fin j → AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β), (∀ i, D.SmallRangeSequence 𝒞 a (P i)) ∧ y =
        D.eval_padic_coordinates (∏ i, P i)}

private theorem coefficient_space_le_block_space (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (a : ℕ) :
    D.indexed_padic_submodule 𝒞 a ≤ D.is_unit_of_specialized_block_matrix ((D.N + 1) * D.k : ℕ) :=
  Submodule.span_le.2 (by rintro _ ⟨P, ⟨R, -, hP, -, -⟩, rfl⟩; exact D.padic_coordinates_mem_filtered_piece hP)

private theorem coefficient_space_pow_le_product_space (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (a j : ℕ) :
    D.indexed_padic_submodule 𝒞 a ^ j ≤ D.indexed_span 𝒞 a j := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [indexed_padic_submodule, indexed_span, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨P₀, hP₀, rfl⟩, _, ⟨P, hP, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons P₀ P, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP₀
      · simpa using hP i
    · rw [Fin.prod_univ_succ, map_mul]
      simp

private theorem indexed_polynomial_block_bound (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    (𝒞 a ⊔ D.witt_constraint_polynomials) ^ ((D.H + 2) ^ a) * D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry a) ≤ D.is_unit_of_specialized_block_matrix D.length_height_power_bound := by
  refine (D.mul_le_add_weight ((pow_le_pow_left' (D.spanning_family_sup_constraint 𝒞 h𝒞 ha) _).trans (D.span_pow_le_span_powers _))
    le_rfl).trans (D.matrix_subspace_mono ?_)
  have h := D.indexed_degree_le_bound ha
  have h' : (((D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomial_list_entry a : ℕ) : ℝ) ≤ D.length_height_power_bound := by
    exact_mod_cast (by omega : (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomial_list_entry a ≤ D.length_height_power_bound)
  push_cast at h' ⊢
  linarith

private theorem scaled_block_le_lie_word_bound (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ}
    (ha : a ≤ D.len)
    (h_le_549 : D.submodule_growth_condition 𝒞 a) :
    (𝒞 a ⊔ D.witt_constraint_polynomials) ^ ((D.H + 2) ^ a) * D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry a) ≤ D.lie_word_functional_of_index_bounds (3 * a) := by
  intro y hy
  obtain ⟨Q, -, hQ⟩ := D.exists_weighted_polynomial_representation (D.indexed_polynomial_block_bound 𝒞 h𝒞 ha hy)
  exact ⟨Q, hQ, h_le_549 y hy Q hQ⟩

private theorem prime_power_window_comparison {i j : ℕ} (h : D.exp_bound_of_based_comparison i ≤ D.exp_bound_of_based_comparison j) : D.lie_word_functional_of_index_bounds i ≤ D.lie_word_functional_of_index_bounds j := by
  rintro y ⟨Q, hQ, hl⟩
  exact ⟨Q, hQ, mul_le_mul' (sup_le_sup_right h _) le_rfl hl⟩

private theorem small_range_sequence_estimate (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ}
    (ha : a < D.len)
    (h_le_549 : D.submodule_growth_condition 𝒞 a) (P : Fin ((D.H + 1) * (D.H + 2) ^ a) → AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β))
    (hP : ∀ i, D.SmallRangeSequence 𝒞 a (P i)) {z : D.Field} {exists_common_pullback_ring : ℕ} (hz : z ∈ D.is_unit_of_specialized_block_matrix exists_common_pullback_ring)
    (hb : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) + exists_common_pullback_ring ≤ D.length_height_power_bound) :
    D.eval_padic_coordinates (∏ i, P i) * z ∈ D.lie_word_functional_of_index_bounds (3 * (a + 1)) := by
  choose R hR using hP
  have valuation_test_element : ∏ i, P i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (((D.H + 1) * (D.H + 2) ^ a * D.k : ℕ) : ℝ) := by
    have := D.fin_prod_mem_weight_filtration_mul Finset.univ P fun i _ => (hR i).2.1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hgA := D.padic_coordinates_mem_filtered_piece valuation_test_element
  have hy : D.eval_padic_coordinates (∏ i, P i) * z ∈ D.is_unit_of_specialized_block_matrix D.length_height_power_bound :=
    D.matrix_subspace_mono (by exact_mod_cast hb) (D.span_nat_cast_mul_le _ _ (Submodule.mul_mem_mul hgA hz))
  have hz' : z ∈ D.is_unit_of_specialized_block_matrix D.length_height_power_bound := D.matrix_subspace_mono
      (by exact_mod_cast (show exists_common_pullback_ring ≤ D.length_height_power_bound by omega)) hz
  obtain ⟨Q, h_loc_7783, hQ⟩ := D.exists_weighted_polynomial_representation hy
  obtain ⟨O, h_arg_12968, hO⟩ := D.exists_weighted_polynomial_representation hz'
  obtain ⟨RationalGradedStabilizer, h_arg_5150, h_le_4957⟩ := D.coordinate_transition_compatible hgA
  refine ⟨Q, hQ, ?_⟩
  have polynomial_relation_iff : 2 ≤ D.length_height_power_bound := by
    have hh : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
    have hw : 1 ≤ D.eq_pairing_of_step_bounds := Nat.mul_pos (by omega) (by omega)
    unfold length_height_power_bound
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) hh
  obtain ⟨hn1, hn2, hn3, h_le_4618, h_loc_18914, h_loc_18354, h_loc_15466⟩ := auxiliary_degree_bounds_1 (t := D.t) polynomial_relation_iff
    (show (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) ≤ D.length_height_power_bound by omega) D.degree_expression_le_cutoff
  set extend_rational_matrix_algebra := (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) with h_loc_5200
  set b := (D.n * D.N + 1) * extend_rational_matrix_algebra + 1 with hb'
  have hrel : RationalGradedStabilizer * O = D.padic_coordinate_data ^ (D.n * extend_rational_matrix_algebra) * Q := by
    apply IsFractionRing.injective (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field
    rw [map_mul, map_mul, map_pow, h_le_4957, hO, hQ, show D.auxiliary_substitution_3 = D.n * D.length_height_power_bound from rfl]
    ring
  have hst : D.extend_boolean_coordinates_1 (D.T (∏ i, P i)) ∈ D.exp_bound_of_based_comparison (3 * a + 2) :=
    D.weight_filtration_substitution_2 𝒞 h𝒞 ha h_le_549 P R hR
  have h_loc_1268 : 2 * b ≤ D.k' :=
    hn1.trans ((Nat.le_self_pow (by norm_num) _ : D.c ≤ D.c ^ 3).trans D.cube_le)
  have h_loc_23078 : ∏ i, P i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (b : ℝ) := by
    have h1 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ extend_rational_matrix_algebra := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : extend_rational_matrix_algebra ≤ (D.n * D.N + 1) * extend_rational_matrix_algebra := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ b := by omega
    exact w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le valuation_test_element (by exact_mod_cast h3)
  have h_mem_571 : RationalGradedStabilizer ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (b : ℝ) :=
    w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le h_arg_5150
        (by exact_mod_cast (show (D.n * D.N + 1) * extend_rational_matrix_algebra ≤ b by omega))
  have trace_bound_of_entry_bounds := D.transfer (by omega) h_loc_1268 hn2 h_loc_23078 h_mem_571 h_le_4957.symm
  have h_loc_22248 : D.relation_term_substitution RationalGradedStabilizer * D.relation_term_substitution O = D.relation_term_substitution D.padic_coordinate_data ^ (D.n * extend_rational_matrix_algebra) * D.relation_term_substitution Q := by
    rw [← map_mul, hrel, map_mul, map_pow]
  have local_valuation_transfer_of_variable_family : D.relation_term_substitution D.padic_coordinate_data ^ (D.n * (2 * b) + D.n * extend_rational_matrix_algebra) * D.relation_term_substitution Q =
      D.extend_boolean_coordinates_1 (D.T (∏ i, P i)) * (D.relation_term_substitution O * D.relation_term_substitution
          D.padic_coordinate_data ^ (D.n * extend_rational_matrix_algebra + D.n * (2 * b - 1))) -
        (D.relation_term_substitution D.padic_coordinate_data ^ (D.n * extend_rational_matrix_algebra + D.n * (2 * b - 1)) * D.extend_boolean_coordinates_1 (D.T (∏ i, P i)) -
          D.relation_term_substitution D.padic_coordinate_data ^ (D.n * (2 * b)) * D.relation_term_substitution RationalGradedStabilizer) * D.relation_term_substitution O := by
    linear_combination (-(D.relation_term_substitution D.padic_coordinate_data ^ (D.n * (2 * b)))) * h_loc_22248
  have h_mem_1013 : D.relation_term_substitution O ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (((D.n * D.N + 1) * D.length_height_power_bound : ℕ) : ℝ) :=
    D.relation_substitution_mem (by rw [Pi.one_comp]; exact h_arg_12968)
  have h_loc_2456 := mul_mem_weight_filtration_add_2 h_mem_1013 (pow_mem_weight_filtration_4 D.substitution_mem_weight_filtration_2 (D.n * extend_rational_matrix_algebra + D.n * (2 * b - 1)))
  have hmem : D.relation_term_substitution D.padic_coordinate_data ^ (D.n * (2 * b) + D.n * extend_rational_matrix_algebra) * D.relation_term_substitution Q ∈
      (D.exp_bound_of_based_comparison (3 * a + 2) ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    rw [local_valuation_transfer_of_variable_family]
    refine sub_mem ?_ ?_
    · refine mem_mul_weight_filtration_mono_1 le_rfl ?_ (Submodule.mul_mem_mul (Submodule.mem_sup_left hst) h_loc_2456)
      exact_mod_cast h_le_4618
    · refine mem_mul_weight_filtration_mono_1 le_sup_right ?_ (mul_mem_mul_weight_filtration trace_bound_of_entry_bounds h_mem_1013)
      exact_mod_cast hn3
  have hB : D.relation_term_substitution Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.c : ℝ) :=
    w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le (D.relation_substitution_mem (by rw [Pi.one_comp]; exact h_loc_7783))
      (by exact_mod_cast h_loc_18354)
  have h_mem_510 : D.relation_term_substitution Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) D.τ (D.c : ℝ) :=
    w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le (D.relation_substitution_mem
      (D.mem_weight_filtration_of_scaled_bound (ω := D.τ ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
          (t := D.t)
        (Nat.cast_nonneg _) (fun l => (D.parameter_bounds _).2) h_loc_7783)) (by exact_mod_cast h_loc_15466)
  have hcan := D.weight_filtration_substitution_1 (j := 3 * a + 2) (by omega) h_loc_18914 le_rfl hB h_mem_510 hmem
  rw [show 3 * (a + 1) = 3 * a + 2 + 1 by ring]
  have h1 : D.relation_term_substitution Q * 1 ∈ (D.exp_bound_of_based_comparison (3 * a + 2 + 1) ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1
      ((D.c ^ 2 : ℕ) : ℝ) :=
    Submodule.mul_mem_mul (Submodule.mem_sup_left hcan) (one_mem_weight_filtration_zero_1 (by positivity))
  rwa [mul_one] at h1

theorem submodule_growth_succ (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ} (ha : a < D.len)
    (h_le_549 : D.submodule_growth_condition 𝒞 a) : D.submodule_growth_condition 𝒞 (a + 1) := by
  intro y hy Q hQ
  suffices hg : y ∈ D.lie_word_functional_of_index_bounds (3 * (a + 1)) by
    obtain ⟨Q', hQ', hl⟩ := hg
    have : Q = Q' := IsFractionRing.injective (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field (hQ.trans hQ'.symm)
    subst this
    exact hl
  have hM : (D.H + 2) ^ (a + 1) = (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := by
    rw [pow_succ]; ring
  have h_loc_11972 : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.eq_pairing_of_step_bounds + D.polynomial_list_entry (a + 1) ≤
      D.polynomial_list_entry a := by
    have h := D.indexed_polynomial_succ_le ha
    have : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.eq_pairing_of_step_bounds ≤
        D.eq_pairing_of_step_bounds * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [← hM, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have h_le_6443 : D.polynomial_list_entry a ≤ D.length_height_power_bound := by
    have := D.indexed_degree_le_bound ha.le; omega
  have h_le_3285 : (D.N + 1) * D.k + D.k ≤ D.eq_pairing_of_step_bounds := D.pairing_budget_le
  have h_mem_2526 : D.is_unit_of_specialized_block_matrix D.k ≤ D.is_unit_of_specialized_block_matrix D.k := le_rfl
  have h_loc_6197 : D.indexed_padic_submodule 𝒞 a * D.is_unit_of_specialized_block_matrix D.k ≤ D.is_unit_of_specialized_block_matrix D.eq_pairing_of_step_bounds :=
    (D.mul_le_add_weight (D.coefficient_space_le_block_space 𝒞 a) h_mem_2526).trans (D.matrix_subspace_mono (by exact_mod_cast h_le_3285))
  have h_le_5722 : (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k ≤ D.is_unit_of_specialized_block_matrix D.eq_pairing_of_step_bounds := D.specialized_block_product_bound 𝒞 h𝒞 ha.le
  have hlo_148 : ∀ {Z : Submodule (padic_matrix_set_transform p) D.Field} {x : ℕ}, Z ≤ D.is_unit_of_specialized_block_matrix x → ∀ j : ℕ, Z ^ j ≤
      D.is_unit_of_specialized_block_matrix (j * x : ℕ) :=
    fun int_109 j => (pow_le_pow_left' int_109 j).trans ((D.span_pow_le_span_powers j).trans (by push_cast; exact le_rfl))
  have hsup : 𝒞 (a + 1) ⊔ D.witt_constraint_polynomials ≤
      D.indexed_padic_submodule 𝒞 a * D.is_unit_of_specialized_block_matrix D.k ⊔ (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k := by
    intro q hq
    obtain ⟨P, R, o, v, hPR, ho, wed_100, rfl⟩ := D.exists_local_analytic_coefficient 𝒞 h𝒞 ha hq
    exact Submodule.mem_sup.2 ⟨_, Submodule.mul_mem_mul
        (Submodule.subset_span ⟨P, ⟨R, hPR⟩, rfl⟩) ho, v, wed_100, rfl⟩
  refine ((mul_le_mul' (pow_le_pow_left' hsup _) le_rfl).trans ?_) hy
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul, hM]
  refine Finset.sum_induction _ (· ≤ D.lie_word_functional_of_index_bounds (3 * (a + 1)))
    (fun A B hA hB => by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun j hj => ?_
  have h_loc_12511 : j ≤ (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (mul_le_mul' le_rfl (D.nat_cast_le_one_of_nonarchimedean_2 _)) le_rfl).trans ?_
  rw [mul_one]
  generalize hL : (D.H + 1) * (D.H + 2) ^ a = L at h_loc_12511 h_loc_11972 ⊢
  generalize hm : (D.H + 2) ^ a = m at h_loc_12511 h_loc_11972 ⊢
  rcases le_or_gt j L with h_loc_132 | h_loc_132
  ·
    obtain ⟨r, hr⟩ : ∃ r, m + L - j = m + r := ⟨L - j, by omega⟩
    have e : (D.indexed_padic_submodule 𝒞 a * D.is_unit_of_specialized_block_matrix D.k) ^ j *
        ((𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) ^ (m + L - j) *
        D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry (a + 1)) = (𝒞 a ⊔ D.witt_constraint_polynomials) ^ m * (D.is_unit_of_specialized_block_matrix D.k ^ m *
          ((𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) ^ r * (D.indexed_padic_submodule 𝒞 a * D.is_unit_of_specialized_block_matrix D.k) ^ j *
            D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry (a + 1))) := by
      rw [hr, pow_add, mul_pow]; ring
    rw [e]
    refine (mul_le_mul' le_rfl ?_).trans
        ((show (𝒞 a ⊔ D.witt_constraint_polynomials) ^ m * D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry a) ≤ D.lie_word_functional_of_index_bounds (3 * a) by
      rw [← hm]; exact D.scaled_block_le_lie_word_bound 𝒞 h𝒞 ha.le h_le_549).trans
      (D.prime_power_window_comparison (D.exp_bound_triple_le_succ a)))
    refine (D.mul_le_add_weight (D.mul_le_add_weight (D.mul_le_add_weight (hlo_148 h_mem_2526 m) (hlo_148 h_le_5722 r)) (hlo_148 h_loc_6197 j))
        le_rfl).trans
      (D.matrix_subspace_mono ?_)
    have : m * D.k + r * D.eq_pairing_of_step_bounds + j * D.eq_pairing_of_step_bounds + D.polynomial_list_entry (a + 1) ≤ D.polynomial_list_entry a := by
      have h1 : m * D.k ≤ m * D.eq_pairing_of_step_bounds := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * D.eq_pairing_of_step_bounds + j * D.eq_pairing_of_step_bounds = L * D.eq_pairing_of_step_bounds := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.eq_pairing_of_step_bounds = m * D.eq_pairing_of_step_bounds + L * D.eq_pairing_of_step_bounds := Nat.add_mul _ _ _
      omega
    exact_mod_cast this
  ·
    obtain ⟨s, rfl⟩ : ∃ s, j = L + s := ⟨j - L, by omega⟩
    have e : (D.indexed_padic_submodule 𝒞 a * D.is_unit_of_specialized_block_matrix D.k) ^ (L + s) *
        ((𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) ^ (m + L - (L + s)) *
        D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry (a + 1)) = D.indexed_padic_submodule 𝒞 a ^ L * (D.is_unit_of_specialized_block_matrix D.k ^ L *
          (D.indexed_padic_submodule 𝒞 a * D.is_unit_of_specialized_block_matrix D.k) ^ s * ((𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) ^ (m - s) *
            D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry (a + 1))) := by
      rw [show m + L - (L + s) = m - s by omega, pow_add, mul_pow]; ring
    rw [e]
    have h_loc_2286 : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) +
        (L * D.k + s * D.eq_pairing_of_step_bounds + (m - s) * D.eq_pairing_of_step_bounds + D.polynomial_list_entry (a + 1)) ≤ D.length_height_power_bound := by
      rw [hL]
      have h1 : (D.N + 1) * (L * D.k) + L * D.k ≤ L * D.eq_pairing_of_step_bounds := by
        have := Nat.mul_le_mul_left L h_le_3285
        have e1 : L * ((D.N + 1) * D.k + D.k) = (D.N + 1) * (L * D.k) + L * D.k := by ring
        omega
      have h2 : s * D.eq_pairing_of_step_bounds + (m - s) * D.eq_pairing_of_step_bounds = m * D.eq_pairing_of_step_bounds := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.eq_pairing_of_step_bounds = m * D.eq_pairing_of_step_bounds + L * D.eq_pairing_of_step_bounds := Nat.add_mul _ _ _
      omega
    have hlo_136 : D.is_unit_of_specialized_block_matrix D.k ^ L * (D.indexed_padic_submodule 𝒞 a * D.is_unit_of_specialized_block_matrix D.k) ^ s *
        ((𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) ^ (m - s) * D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry (a + 1)) ≤
          D.is_unit_of_specialized_block_matrix (L * D.k + s * D.eq_pairing_of_step_bounds + (m - s) * D.eq_pairing_of_step_bounds + D.polynomial_list_entry (a + 1) : ℕ) :=
      (D.mul_le_add_weight (D.mul_le_add_weight (D.mul_le_add_weight (hlo_148 h_mem_2526 L) (hlo_148 h_loc_6197 s)) (hlo_148 h_le_5722 (m - s)))
          le_rfl).trans
        (D.matrix_subspace_mono (by push_cast; exact le_rfl))
    refine (mul_le_mul' (D.coefficient_space_pow_le_product_space 𝒞 a L) hlo_136).trans ?_
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine Submodule.span_induction (p := fun x _ => x * z ∈ D.lie_word_functional_of_index_bounds (3 * (a + 1))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, hP, rfl⟩
      subst hL
      exact D.small_range_sequence_estimate 𝒞 h𝒞 ha h_le_549 P hP hz h_loc_2286
    · rw [zero_mul]; exact (D.lie_word_functional_of_index_bounds (3 * (a + 1))).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system
