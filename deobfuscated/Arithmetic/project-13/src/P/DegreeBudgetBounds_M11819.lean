import P.ExistsAlgClosedValuationExtension_M93706
import P.OneMemWeightFiltration_M30497
import P.ExistsFiniteBihomogeneousRelations_M01148

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace polynomial_zero_condition
open w_arith.V.is_adapted_family.WittBaseChange

variable {p : ℕ} [Fact p.Prime]

theorem lifted_variable_mem_weight_filtration_one {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => n) (padic_matrix_set_transform p) (X l) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using mem_weight_filtration_of_total_degree (p := p) (K := padic_matrix_set_transform p) m
      (X l : MvPolynomial ι (padic_matrix_set_transform p)) 1 1 zero_le_one
    fun _ _ => le_rfl

theorem pow_mem_weight_filtration_1 {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (witt_vector_ring p))
    (hN : den.totalDegree ≤ N) :
    (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p (fun _ : α => n) (padic_matrix_set_transform p)) den).coeff 0 ^ p ^ (n - 1) ∈
      weight_filtration_1 p (fun _ : α => n) (padic_matrix_set_transform p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := witt_eval_rename (p := p) (K := padic_matrix_set_transform p) m (id : α → α) den
  rw [rename_id, ghost_component_eq_coeff_zero_pow] at h
  rw [Nat.add_sub_cancel, witt_vector_mv_polynomial_eval, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le
      (mem_weight_filtration_of_total_degree (p := p) (K := padic_matrix_set_transform p) m
    (map (witt_ghost_component_1 (padic_matrix_set_transform p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (bivariate_total_degree_map_le _ den).trans hN

theorem mem_weight_filtration_of_scaled_bound {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : AnalyticCoordinateData (padic_matrix_set_transform p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c) : A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (t₀ * c) := by
  refine mem_iff_support_weight_le.2 fun a ha => (adjoint_bound_mono hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 h a ha) h₀)
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

end polynomial_zero_condition

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

open w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound (mem_mul_weight_filtration_mono_1 mem_mul_weight_filtration_2 one_mem_weight_filtration_zero_1)
open w_arith.V.is_adapted_family.ArithmeticPolynomials_4 (mem_binary_padic_weight_filtration_of_le fin_prod_mem_weight_filtration)

private theorem prod_eval_mem_scaled_block {w : ℝ} : ∀ {L : ℕ} (x : Fin L → AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)),
    (∀ i, D.eval_padic_coordinates (x i) ∈ D.is_unit_of_specialized_block_matrix w) → D.eval_padic_coordinates (∏ i, x i) ∈ D.is_unit_of_specialized_block_matrix (L * w)
  | 0, _, _ => by simpa using D.polynomial_relation_mem_ideal
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.matrix_subspace_mono (le_of_eq (by push_cast; ring))
        (D.span_nat_cast_mul_le _ _ (Submodule.mul_mem_mul (hx 0)
      (prod_eval_mem_scaled_block (fun i => x i.succ) fun i => hx i.succ)))

private theorem mul_mem_filtered_product {M : Submodule (padic_matrix_set_transform p) D.Field} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.is_unit_of_specialized_block_matrix a)
    (hy : y ∈ D.is_unit_of_specialized_block_matrix b) : x * y ∈ M * D.is_unit_of_specialized_block_matrix (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.span_nat_cast_mul_le a b) : _ ≤ _) h

private theorem mul_mem_pow_filtered_product {M : Submodule (padic_matrix_set_transform p) D.Field} {m : ℕ} {a b : ℝ}
    {x y : D.Field}
    (hx : x ∈ M * D.is_unit_of_specialized_block_matrix a) (hy : y ∈ M ^ m * D.is_unit_of_specialized_block_matrix b) : x * y ∈ M ^ (m + 1) * D.is_unit_of_specialized_block_matrix (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.span_nat_cast_mul_le a b) : _ ≤ _) h

private theorem pow_le_scaled_block {M : Submodule (padic_matrix_set_transform p) D.Field} {c : ℝ} (h : M ≤ D.is_unit_of_specialized_block_matrix c) :
    ∀ m : ℕ, M ^ m ≤ D.is_unit_of_specialized_block_matrix (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.polynomial_relation_mem_ideal
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (pow_le_scaled_block h m) h).trans ((D.span_nat_cast_mul_le _ _).trans
      (D.matrix_subspace_mono (le_of_eq (by push_cast; ring))))

private theorem exists_filtered_matrix_family (M : Submodule (padic_matrix_set_transform p) D.Field) {k w : ℝ} (u : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β))
    (hu : u ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1) : ∀ (L : ℕ) (r v : Fin L → AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)),
    (∀ i, r i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 k) → (∀ i, v i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (k + 1)) →
    (∀ i, D.eval_padic_coordinates (u * r i + v i) ∈ D.is_unit_of_specialized_block_matrix w) → (∀ i, D.eval_padic_coordinates (u * r i) ∈ D.is_unit_of_specialized_block_matrix w) →
    (∀ i, D.eval_padic_coordinates (v i) ∈ M * D.is_unit_of_specialized_block_matrix w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (L * (k + 1) - e),
      D.eval_padic_coordinates (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.is_unit_of_specialized_block_matrix (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, one_mem_weight_filtration_zero_1 (by simp), by simp⟩
  | succ L ih =>
    intro r v hr wed_100 hx nonvanishing_on_closed_ball_of_preconnected h_loc_5876 e m h
    have hx' : ∀ i, u * r i + v i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (k + 1) := fun i =>
      add_mem (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hu (hr i)) (by linarith)) (wed_100 i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := fin_prod_mem_weight_filtration (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.prod_eval_mem_scaled_block _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => wed_100 _)
      (fun i => hx _) (fun i => nonvanishing_on_closed_ball_of_preconnected _) (fun i => h_loc_5876 _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => wed_100 _)
      (fun i => hx _) (fun i => nonvanishing_on_closed_ball_of_preconnected _) (fun i => h_loc_5876 _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (hr 0) hW₁) (by push_cast; linarith)
    · exact mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (wed_100 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.eval_padic_coordinates _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.matrix_subspace_mono (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mul_mem_filtered_product h₁ (nonvanishing_on_closed_ball_of_preconnected 0))
    · rw [map_mul D.eval_padic_coordinates (v 0)]
      exact (mul_le_mul' le_rfl (D.matrix_subspace_mono (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mul_mem_pow_filtered_product (h_loc_5876 0) h₂)

private theorem deg_101 {n N T c constantZero_1 : ℕ} (hT : 1 ≤ T) (hB0 : constantZero_1 ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * constantZero_1 * N ≤ (n * N + 1) * T ∧
      n * T - n * constantZero_1 + (n * constantZero_1 + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * constantZero_1) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have h_le_169 : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have h_le_2865 : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * constantZero_1 ≤ n * T := Nat.mul_le_mul_left _ hB0
  have h_le_4595 : n * T ≤ n * X := Nat.mul_le_mul_left _ h_le_169
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * constantZero_1 * N ≤ X := by
    calc n * constantZero_1 * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have hn2 : n * (2 * X - 1) ≤ 2 * (n * X) := by
    rw [Nat.mul_sub, mul_one]
    have : n * (2 * X) = 2 * (n * X) := by ring
    omega
  have hcc : 16 * (s * X) ≤ c * c := by
    have := Nat.mul_le_mul (show 4 * X ≤ c by omega) (show 4 * s ≤ c by omega)
    nlinarith
  have h_le_8572 : X ≤ s * X := Nat.le_mul_of_pos_left _ hs1
  have h_le_5949 : (n * T - n * constantZero_1) * N ≤ X := by
    calc (n * T - n * constantZero_1) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩

private theorem weight_filtration_mul_bound (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field)
    (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ}
    (ha : a < D.len) (h_le_549 : D.submodule_growth_condition 𝒞 a) {d : ℕ} (hd : d ≤ D.length_height_power_bound)
    {A : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)}
    (hA : A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 d)
    (hy : D.eval_padic_coordinates A ∈ (𝒞 a ⊔ D.witt_constraint_polynomials) ^ ((D.H + 2) ^ a) * D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry a)) :
    D.extend_boolean_coordinates_1 (D.T A) ∈ D.exp_bound_of_based_comparison (3 * a + 1) := by
  have hn := D.cast_index_pos
  have positive_matrix_family_data := D.cartier_image_condition_1 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨constantZero_1, hB0⟩ : ∃ constantZero_1, constantZero_1 = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomial_list_entry a := ⟨_, rfl⟩
  have h_le_6775 : constantZero_1 ≤ D.length_height_power_bound := by rw [hB0]; have := D.indexed_degree_le_bound ha.le; omega
  have htop : 1 ≤ D.length_height_power_bound := by
    have : 0 < D.length_height_power_bound := by unfold length_height_power_bound eq_pairing_of_step_bounds; positivity
    omega
  have hc := D.degree_expression_le_cutoff
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, hlo_107, hK1, hK2⟩ := deg_101 htop h_le_6775 hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.length_height_power_bound := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN hlo_107 hK1 hK2
  have h_le_385 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.cube_le
  have hle_123 : D.length_height_power_bound ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_le_1185 : 𝒞 a ≤ D.is_unit_of_specialized_block_matrix D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have h_loc_21313 : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_loc_15795 : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h_le_6002 : 𝒞 a ⊔ D.witt_constraint_polynomials ≤ D.is_unit_of_specialized_block_matrix ((D.N + 1) * D.k : ℕ) :=
    sup_le (h_le_1185.trans (D.matrix_subspace_mono h_loc_21313)) (D.witt_constraints_le_block.trans (D.matrix_subspace_mono h_loc_15795))
  have h_mem_824 : D.eval_padic_coordinates A ∈ D.is_unit_of_specialized_block_matrix constantZero_1 := by
    have := (mul_le_mul' (D.pow_le_scaled_block h_le_6002 _) le_rfl : _ ≤ _) hy
    exact D.matrix_subspace_mono (le_of_eq (by rw [hB0]; push_cast; ring)) (D.span_nat_cast_mul_le _ _ this)
  obtain ⟨entry_condition, h_ne_zero_368, h_arg_2296⟩ := D.coordinate_transition_compatible h_mem_824
  have h_le_6614 : D.n * constantZero_1 ≤ D.auxiliary_substitution_3 := Nat.mul_le_mul_left _ h_le_6775
  have trace_bound_of_entry_bounds := D.transfer (b := b) (e := D.n * constantZero_1) hb1 (hbc.trans (by nlinarith [h_le_385])) heN
    (mem_binary_padic_weight_filtration_of_le hA (by exact_mod_cast hd.trans hle_123))
    (mem_binary_padic_weight_filtration_of_le h_ne_zero_368 (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ h_le_6775)) h_arg_2296.symm
  have hQ := h_le_549 _ hy (entry_condition * D.padic_coordinate_data ^ (D.auxiliary_substitution_3 - D.n * constantZero_1)) (by
    rw [map_mul, h_arg_2296, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' h_le_6614, pow_add]
    ring)
  have h_loc_13903 : D.relation_term_substitution D.padic_coordinate_data ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.N :=
    (D.cartier_image_condition_1 _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact polynomial_zero_condition.pow_mem_weight_filtration_1 hn D.den D.denominator_bound_1)
  have hE : D.relation_term_substitution D.padic_coordinate_data ^ ((D.auxiliary_substitution_3 - D.n * constantZero_1) + (D.n * constantZero_1 + D.n * (2 * b - 1))) *
      D.extend_boolean_coordinates_1 (D.T A) ∈ (D.exp_bound_of_based_comparison (3 * a) ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1
          ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.relation_term_substitution D.padic_coordinate_data ^ ((D.auxiliary_substitution_3 - D.n * constantZero_1) + (D.n * constantZero_1 + D.n * (2 * b - 1))) *
        D.extend_boolean_coordinates_1 (D.T A) = (D.relation_term_substitution D.padic_coordinate_data ^ (D.n * constantZero_1 + D.n * (2 * b - 1)) * D.extend_boolean_coordinates_1
            (D.T A) -
          D.relation_term_substitution D.padic_coordinate_data ^ (D.n * (2 * b)) * D.relation_term_substitution entry_condition) * D.relation_term_substitution
              D.padic_coordinate_data ^ (D.auxiliary_substitution_3 - D.n * constantZero_1) +
        D.relation_term_substitution (entry_condition * D.padic_coordinate_data ^ (D.auxiliary_substitution_3 - D.n * constantZero_1)) * D.relation_term_substitution
            D.padic_coordinate_data ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (mem_mul_weight_filtration_mono_1 le_sup_right ?_
      (w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mul_mem_mul_weight_filtration trace_bound_of_entry_bounds (pow_mem_weight_filtration_4 h_loc_13903 _)))
      (mem_mul_weight_filtration_mono_1 le_rfl ?_ (w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mul_mem_mul_weight_filtration hQ
          (pow_mem_weight_filtration_4 h_loc_13903 _)))
    · rw [auxiliary_substitution_3]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.length_height_power_bound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound :=
        Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.extend_boolean_coordinates_1 (D.T A) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.c := by
    have h1 := D.transcendental_inverse_valuation_criterion 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine mem_binary_padic_weight_filtration_of_le (positive_matrix_family_data.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have h_mem_510 : D.extend_boolean_coordinates_1 (D.T A) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) D.τ D.c := by
    have h0 := polynomial_zero_condition.mem_weight_filtration_of_scaled_bound (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t)
        (fun l => (D.parameter_bounds _).2) hA
    have h1 := D.transcendental_inverse_valuation_criterion (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.parameter_bounds _) h0
    refine mem_binary_padic_weight_filtration_of_le (positive_matrix_family_data.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1) := by
        have : D.length_height_power_bound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound :=
            Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.weight_filtration_substitution_1 (j := 3 * a) (by omega)
      (by rw [auxiliary_substitution_3]; exact hlo_107) le_rfl hBc h_mem_510 hE

theorem weight_filtration_substitution_2 (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) {a : ℕ}
    (ha : a < D.len)
    (h_le_549 : D.submodule_growth_condition 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k ∧
      R i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k ∧
      D.eval_padic_coordinates (P i - left_coordinate_data p (padic_matrix_set_transform p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.witt_constraint_polynomials) * D.is_unit_of_specialized_block_matrix D.k) :
    D.extend_boolean_coordinates_1 (D.T (∏ i, P i)) ∈ D.exp_bound_of_based_comparison (3 * a + 2) := by
  have hn := D.cast_index_pos
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have positive_matrix_family_data := D.cartier_image_condition_1 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.eq_pairing_of_step_bounds ∧ (D.N + 1) * D.k ≤ D.eq_pairing_of_step_bounds ∧ (D.N + 1) * (D.k + 1) ≤ D.eq_pairing_of_step_bounds := by
    unfold eq_pairing_of_step_bounds
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _),
        Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have h_le_5674 : L * D.eq_pairing_of_step_bounds ≤ D.polynomial_list_entry a := by
    have h1 := D.indexed_polynomial_succ_le ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.eq_pairing_of_step_bounds ≤ D.eq_pairing_of_step_bounds * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have h_loc_11972 := D.indexed_degree_le_bound ha.le
  have h_le_2973 : L * (D.k + 1) ≤ D.length_height_power_bound := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.length_height_power_bound + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.degree_expression_le_cutoff
    have : D.length_height_power_bound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound :=
        Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) *
        (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have h_le_385 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.cube_le
  obtain ⟨ub, valuation_polynomial_data⟩ : ∃ ub, ub = left_coordinate_data p (padic_matrix_set_transform p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← valuation_polynomial_data] at hP
  have h_mem_441 : ub ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1 := by
    rw [valuation_polynomial_data, w_arith.V.is_adapted_family.WittBaseChange.left_coordinate_inclusion]
    exact polynomial_zero_condition.lifted_variable_mem_weight_filtration_one hn _
  have h_loc_1390 : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [valuation_polynomial_data, w_arith.V.is_adapted_family.ArithmeticPolynomials_4.left_coordinate_apply, ← map_pow, D.le_map_matrix_of_local_hom]
  have h_loc_2671 : D.extend_boolean_coordinates_1 ub = disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (X (D.exists_alg_closed_valuation_extension (3 * a + 1))) := by
    have mat_106 : D.exists_alg_closed_valuation_extension (3 * a + 1) = .inl (.inl (D.u a)) := by
      simp only [exists_alg_closed_valuation_extension, h31, h3a, ↓reduceIte]
    rw [mat_106, valuation_polynomial_data, w_arith.V.is_adapted_family.WittBaseChange.left_coordinate_inclusion, extend_boolean_coordinates_1, positive_matrix_family_data.2.2.2.1, rename_X]
  have h_le_3285 : D.is_unit_of_specialized_block_matrix D.k ≤ D.is_unit_of_specialized_block_matrix D.eq_pairing_of_step_bounds :=
      D.matrix_subspace_mono (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)}, A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c → (D.N + 1) * c ≤
      D.eq_pairing_of_step_bounds →
      D.eval_padic_coordinates A ∈ D.is_unit_of_specialized_block_matrix D.eq_pairing_of_step_bounds := fun hA h_loc_8932 =>
    D.matrix_subspace_mono (by exact_mod_cast h_loc_8932) (D.padic_coordinates_mem_filtered_piece hA)
  have nonvanishing_on_closed_ball_of_preconnected : ∀ i, ub * R i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 h_mem_441 (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.exists_filtered_matrix_family (𝒞 a ⊔ D.witt_constraint_polynomials) (k := D.k) (w := D.eq_pairing_of_step_bounds) ub h_mem_441 _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (mem_binary_padic_weight_filtration_of_le (hP i).2.1 (by linarith))
        (mem_binary_padic_weight_filtration_of_le (nonvanishing_on_closed_ball_of_preconnected i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (nonvanishing_on_closed_ball_of_preconnected i) hw.2.2) (fun i => (mul_le_mul' le_rfl h_le_3285 : _ ≤ _) (hP i).2.2.2) e
        ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have h_loc_16342 : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h_mem_1346 : A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration _ fun i => (hP i).2.1)
        (by rw [← hL]; exact h_loc_16342))
      (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_mem_441 e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.weight_filtration_mul_bound 𝒞 h𝒞 ha h_le_549 h_le_2973 h_mem_1346
    ((mul_le_mul' le_rfl (D.matrix_subspace_mono (by rw [← hL]; exact_mod_cast h_le_5674)) : _ ≤ _) hdiff)
  have h_mem_1151 : ∀ x, x ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k' → x ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (padic_matrix_set_transform p) {disjoint_average_norm_dist_bounds p _ (padic_matrix_set_transform p) (X (D.exists_alg_closed_valuation_extension (3 * a + 1))) ^ D.exists_polynomial_gl_curve_of_nilpotent (3 * a + 1)} ⊔
          D.analytic_coordinate_submodule ⊔
        D.exp_bound_of_based_comparison (3 * a + 1)) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k' → x ∈ D.exp_bound_of_based_comparison (3 * a + 2) := by
    intro x h1 h2 h3
    unfold exp_bound_of_based_comparison weighted_poly_filtration
    exact w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.weight_filtration_estimate_1 h1 h2 fun _ => h3
  have exists_weighted_homogeneous_monic_relation : ∀ {d : ℝ} {F : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)}, F ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 d → d ≤ D.length_height_power_bound →
      D.extend_boolean_coordinates_1 (D.T F) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.transcendental_inverse_valuation_criterion 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine mem_binary_padic_weight_filtration_of_le (positive_matrix_family_data.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.length_height_power_bound + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans h_le_385
    push_cast at this ⊢
    linarith
  refine h_mem_1151 _ (exists_weighted_homogeneous_monic_relation (fin_prod_mem_weight_filtration _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.length_height_power_bound := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h_le_2973
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.transcendental_inverse_valuation_criterion (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.parameter_bounds _)
      (fin_prod_mem_weight_filtration _ fun i => (hP i).1)
    refine mem_binary_padic_weight_filtration_of_le (positive_matrix_family_data.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, h_loc_1390, map_add, map_mul, map_pow, h_loc_2671,
      show D.exists_polynomial_gl_curve_of_nilpotent (3 * a + 1) = e by simp only [exists_polynomial_gl_curve_of_nilpotent, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (exists_weighted_homogeneous_monic_relation hW ?_)) (mem_mul_weight_filtration_2 (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.length_height_power_bound := by exact_mod_cast h_le_2973
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

private theorem exists_analytic_coordinate_data {r w : D.Field} (hr : r ∈ D.witt_constraint_polynomials)
    (hw : w ∈ D.is_unit_of_specialized_block_matrix D.length_height_power_bound) :
    ∃ Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.padic_coordinate_data ^ D.auxiliary_substitution_3 * (r * w) ∧
      D.relation_term_substitution Q ∈ (D.exp_bound_of_based_comparison 0 ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.length_height_power_bound ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.length_height_power_bound ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound := by
      calc (D.n * D.N + 1) * D.length_height_power_bound = 1 * ((D.n * D.N + 1) * D.length_height_power_bound) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.length_height_power_bound) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.degree_expression_le_cutoff)
  have h_le_515 : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.length_height_power_bound := by
      have hw : D.k ≤ D.eq_pairing_of_step_bounds := by
        unfold eq_pairing_of_step_bounds
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold length_height_power_bound
      calc D.k ≤ D.eq_pairing_of_step_bounds := hw
        _ ≤ 2 * D.eq_pairing_of_step_bounds := by omega
        _ ≤ 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.length_height_power_bound ≤ (D.n * D.N + 1) * D.length_height_power_bound := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.cube_le)))
  obtain ⟨Z, -, h_loc_12931, int_109⟩ := D.exists_integral_polynomial_relation hr h_le_515
  obtain ⟨O, hO, h_loc_11557⟩ := D.coordinate_transition_compatible hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, h_loc_12931, h_loc_11557, auxiliary_substitution_3]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right int_109) ?_
  have h_loc_12522 : D.relation_term_substitution O ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((D.n * D.N + 1) * D.length_height_power_bound : ℕ) :=
    ((D.cartier_image_condition_1 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le h_loc_12522 ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem submodule_growth_zero (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞) : D.submodule_growth_condition 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.is_unit_of_specialized_block_matrix (D.polynomial_list_entry 0) ≤ D.is_unit_of_specialized_block_matrix D.length_height_power_bound :=
    D.matrix_subspace_mono (by
      exact_mod_cast Nat.le_of_add_right_le (D.indexed_degree_le_bound (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.padic_coordinate_data ^ D.auxiliary_substitution_3 * y ∧
      D.relation_term_substitution Q' ∈ (D.exp_bound_of_based_comparison 0 ⊔ D.analytic_coordinate_submodule) * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.exists_analytic_coordinate_data hr (hle hw)) ?_
    rintro x z ⟨h_loc_10924, hx, hQx⟩ ⟨eq_zero_of_quadratic_nonpos, hz, hQz⟩
    exact ⟨h_loc_10924 + eq_zero_of_quadratic_nonpos, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end
