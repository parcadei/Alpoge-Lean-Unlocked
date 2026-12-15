import P.ExistsFiniteBihomogeneousRelations_M01148

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

private theorem witt_eval_coefficient {ι : Type} (n : ℕ) (z : ι → witt_vector_ring p)
    (F : MvPolynomial ι (witt_vector_ring p)) {j : ℕ}
    (hj : j < n) :
    ev (padic_matrix_set_transform p) (fun _ : ι => n) z ((eval₂ (WittVector.map C)
        (exists_universal_support_polynomial p (fun _ : ι => n) (padic_matrix_set_transform p)) F).coeff j) =
      (eval z F).coeff j := by
  set e : AnalyticCoordinateData (padic_matrix_set_transform p) n ι →+* padic_matrix_set_transform p := (ev (padic_matrix_set_transform p) (fun _ : ι => n) z :
      AnalyticCoordinateData (padic_matrix_set_transform p) n ι →+* padic_matrix_set_transform p) with he
  have h1 : (WittVector.truncate n).comp ((WittVector.map e).comp (WittVector.map C)) =
      (WittVector.truncate n).comp (RingHom.id (witt_vector_ring p)) := by
    ext w i
    simp [WittVector.coeff_truncate, WittVector.map_coeff, e]
  have h2 : (WittVector.truncate n) ∘ (WittVector.map e ∘ exists_universal_support_polynomial p (fun _ : ι => n) (padic_matrix_set_transform p)) =
      (WittVector.truncate n) ∘ z := by
    funext l
    ext i
    simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, exists_universal_support_polynomial,
        WittVector.coeff_mk, i.2, ↓reduceDIte, e]
    exact aeval_X _ _
  have h3 : WittVector.truncate n (WittVector.map e
      (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (padic_matrix_set_transform p)) F)) =
      WittVector.truncate n (eval z F) := by
    rw [eval₂_comp_left, eval₂_comp_left, h1, h2]
    exact (eval₂_comp_left (WittVector.truncate n) (RingHom.id _) z F).symm
  have h4 := congrArg (fun w => TruncatedWittVector.coeff (⟨j, hj⟩ : Fin n) w) h3
  simpa [WittVector.coeff_truncate, WittVector.map_coeff, e] using h4

private theorem eval_eq_zero_of_mem_coordinate_module (x : (α ⊕ β) ⊕ Bool → witt_vector_ring p)
    (hx : ∀ i, eval x (graph_equations D.den D.num D.ρ i) = 0)
    {G : AnalyticCoordinateData (padic_matrix_set_transform p) D.n ((α ⊕ β) ⊕ Bool)} (hG : G ∈ D.analytic_coordinate_submodule) :
        ev (padic_matrix_set_transform p) (fun _ => D.n) x G = 0 := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hG
  have hcomp : (ev (padic_matrix_set_transform p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
      (ev (padic_matrix_set_transform p) (fun _ : Option (β ⊕ κ) => D.n) D.cubic_splitting_height_estimate) = aeval fun _ => (0 : padic_matrix_set_transform p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    change ev (padic_matrix_set_transform p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x (aeval _ (X v)) = 0
    rw [aeval_X, Data_1.cubic_splitting_height_estimate, witt_eval_coefficient _ _ _ v.2, hx, WittVector.zero_coeff]
  have h0 : m.coeff 0 = 0 := by
    by_contra h
    have := ((mem_restrictSupport_iff (padic_matrix_set_transform p)).1 hm.1) (mem_support_iff.2 h)
    simp [finrank_adjoin_le_card_of_galois_labels] at this
    norm_num at this
  change ((ev (padic_matrix_set_transform p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
    (ev (padic_matrix_set_transform p) (fun _ : Option (β ⊕ κ) => D.n) D.cubic_splitting_height_estimate)) m = 0
  rw [hcomp, aeval_zero', constantCoeff_eq, h0, map_zero]

private theorem span_pow_le_span_powers (b : ℝ) (m : ℕ) : D.is_unit_of_specialized_block_matrix b ^ m ≤ D.is_unit_of_specialized_block_matrix (m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Submodule.one_le.2 D.polynomial_relation_mem_ideal
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans ((D.span_nat_cast_mul_le _ _).trans
        (D.matrix_subspace_mono (by push_cast; linarith)))

private theorem denominator_initial_coeff_power (x : (α ⊕ β) ⊕ Bool → witt_vector_ring p) :
    ev (padic_matrix_set_transform p) (fun _ => D.n) x (D.relation_term_substitution D.padic_coordinate_data) =
      (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 ^ p ^ (D.n - 1) := by
  have hinj : Function.Injective fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool) :=
    fun a b h => Sum.inl_injective (Sum.inl_injective h)
  rw [Data_1.relation_term_substitution, (D.cartier_image_condition_1 _ hinj).2.2.1 (padic_matrix_set_transform p) x, Data_1.padic_coordinate_data, map_pow, witt_vector_mv_polynomial_eval,
      coe_eval₂Hom,
    MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) (witt_eval_coefficient D.n _ D.den D.cast_index_pos)

theorem growth_of_graph_equations (𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field) (h𝒞 : D.ValuedSpanningFamily 𝒞)
    (h_le_549 : D.submodule_growth_condition 𝒞 D.len)
    (x : (α ⊕ β) ⊕ Bool → witt_vector_ring p) (hx : ∀ i, eval x (graph_equations D.den D.num D.ρ i) = 0)
    (h_loc_5765 : witt_polynomial_weight_condition p D.n (3 * D.len) D.k' x
        (graph_equations D.den D.num D.ρ) D.exists_alg_closed_valuation_extension D.exists_polynomial_gl_curve_of_nilpotent D.τ D.bound) :
    (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 = 0 := by
  obtain ⟨-, -, h1⟩ := h𝒞
  have ten_101 := Submodule.pow_mem_pow _ h1 ((D.H + 2) ^ D.len)
  rw [one_pow, mul_pow] at ten_101
  have bounded_field_representation_one : (1 : D.Field) ∈ (𝒞 D.len ⊔ D.witt_constraint_polynomials) ^ ((D.H + 2) ^ D.len) * D.is_unit_of_specialized_block_matrix
      (D.polynomial_list_entry D.len) :=
    mul_le_mul' le_rfl ((D.span_pow_le_span_powers _ _).trans
        (D.matrix_subspace_mono (by exact_mod_cast D.indexed_polynomial_growth_lower_bound))) ten_101
  have hQ := h_le_549 1 bounded_field_representation_one (D.padic_coordinate_data ^ D.auxiliary_substitution_3) (by rw [map_pow, mul_one])
  have exi_115 : ev (padic_matrix_set_transform p) (fun _ => D.n) x (D.relation_term_substitution (D.padic_coordinate_data ^ D.auxiliary_substitution_3)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => ev (padic_matrix_set_transform p) (fun _ => D.n) x y = 0) hQ
      (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    · have ha0 : ev (padic_matrix_set_transform p) (fun _ => D.n) x a = 0 := by
        obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, h_loc_5765 s hs, D.eval_eq_zero_of_mem_coordinate_module x hx hr, add_zero]
      rw [map_mul, ha0, zero_mul]
    · rw [map_add, ha, hb, add_zero]
  rw [map_pow, map_pow, D.denominator_initial_coeff_power] at exi_115
  exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero exi_115)

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system
