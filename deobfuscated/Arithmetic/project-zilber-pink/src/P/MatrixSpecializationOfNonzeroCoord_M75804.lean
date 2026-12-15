import P.ExistsPolynomialOfUnitDerivative_M11057

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.P
open finite_scale_index.valuation_polynomial_data_1 Matrix Polynomial
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext

variable {T : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {V : ValuationSubring ℂ} {p : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'}
theorem field_range_filtration_iff_surjective {χ : κ' →+* κ} : PolynomialGrowthFiltration χ.fieldRange ⊤ 1 ↔ Function.Surjective χ := by
  refine ⟨fun ⟨_, b, h⟩ y => ?_, fun h => ⟨le_top, fun _ => 1, fun y _ =>
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun _ => ⟨y, h y⟩, (Fin.sum_univ_one _).trans (mul_one y)⟩⟩⟩
  have k : ∀ y, ∃ c, χ c * b 0 = y := fun y => ((Submodule.mem_span_range_iff_exists_fun _).1 (h y trivial)).elim fun c e =>
    (c 0).2.imp fun a q => by rw [q, ← e, Fin.sum_univ_one]; rfl
  obtain ⟨⟨c, e⟩, c', rfl⟩ := k 1, k y
  exact ⟨c' / c, by rw [map_div₀, div_eq_mul_inv, inv_eq_of_mul_eq_one_right e]⟩
theorem integral_of_prime_tests {A : Type} [CommRing A] (r : A →+* κ) {b : κ} : r.IsIntegralElem b ↔ ∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → b ∈ O :=
  let _ := r.toAlgebra
  ⟨fun h O => dist_le_of_observable_family_close.T.mem_valuation_subring_of_is_integral_1 h O, dist_le_of_observable_family_close.T.is_integral_of_mem_all_valuation_subrings_1⟩
theorem homogeneous_relation_matrix {ι : Type} [Fintype ι] (O : ValuationSubring κ) (u : ι → κ) (h : ∃ i, u i ≠ 0) {y : κ} (e : O.valuation y = 1) :
    ∃ l, u l ≠ 0 ∧ O.valuation (u l * (y / u l)) = 1 ∧ ∀ i, u i * (y / u l) ∈ O :=
  (eval_weighted_homogeneous_scale O u h).imp fun l a => ⟨a.1, by rwa [mul_div_cancel₀ _ a.1], fun i => by
    rw [mul_div_left_comm]; exact mul_mem (is_unit_at_iff_valuation_eq_one.1 e).2.1 (a.2 i)⟩

theorem matrix_specialization_of_nonzero_coord (G : PairedRepresentationBounds m V p) (R : ReductionCompatible r) (cp : m.theta_family_condition V) {j : ℕ} {b : κ} (d : bidegree_component_1 r j b)
    (h : ∀ c ∈ m.χ, ∀ I, ∃ (N : ℕ) (a : m.A V ⊤), r ⟨_, transfer_derivation_mem G c I⟩ ^ N * b = r a) : r.IsIntegralElem b := (integral_of_prime_tests r).2 fun O o => by
  obtain ⟨l, analytic_at_of_local_condition, l1, exists_square_decomposition_of_quartic⟩ := homogeneous_relation_matrix O (fun i => r (projective_filtration_family m V i)) (exists_nonzero_projective_rank R G) (map_one _)
  obtain ⟨c, hc, I, k, -⟩ := valuation_ring_filtration_estimate G cp (.id κ) _ (fun a _ => o a) exists_square_decomposition_of_quartic l l1
  obtain ⟨N, a, e⟩ := h c hc I
  have := exists_polynomial_of_unit_derivative (O := O.toSubring) (.id κ) _ (fun a _ => o a) exists_square_decomposition_of_quartic a
  rw [(monomial_coefficient_identity R).1 d a (_ ^ N) (by rw [map_pow, mul_comm, e]), eval₂_mul, mul_comm, map_pow, eval₂_pow, eval₂_monomial] at this
  simpa [mul_assoc, analytic_at_of_local_condition] using mul_mem (cancel_nonzero_differentiable_factor (by rw [map_pow, k, one_pow]) this) (pow_mem (o (projective_filtration_family m V l)) j)

theorem homogeneous_descent_of_ratio_generation (pow_100 : exists_dual_derivation_basis_3) (galois_valuation_estimate : matrix_descent_1) : ratio_multiplier_intermediate_valuation_condition := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp h_loc_10734 χ g
  have valuation_polynomial_reduction_1 := fun c hc I => pow_100 T m m V p κ κ r r G G R R can c hc I ⟨_, transfer_derivation_mem G c I⟩ rfl
  obtain ⟨c₀, hc₀, I₀, h₀⟩ := exists_analytic_coordinate_chart G R
  obtain ⟨c₁, hc₁, I₁, h₁⟩ := exists_analytic_coordinate_chart G' R'
  obtain ⟨D₀, d₀⟩ := valuation_polynomial_reduction_1 c₀ hc₀ I₀ h₀
  obtain ⟨D₁, d₁⟩ := pow_100 T m' m' V p κ' κ' r' r' G' G' R' R' can c₁ hc₁ I₁ _ rfl h₁
  have j₀ := right_ne_zero_of_mul (right_ne_zero_of_mul (projective_coordinate_product (r := r) G c₀ I₀ ▸ h₀))
  have j₁ := (_root_.map_ne_zero χ).2 (right_ne_zero_of_mul (right_ne_zero_of_mul (projective_coordinate_product (r := r') G' c₁ I₁ ▸ h₁)))
  obtain ⟨θ, e₀⟩ : ∃ θ, θ = r ⟨_, relation_mem_top_algebra G I₀⟩ * (of fun i b => D₀ i (χ (r' (projective_filtration_family m' V (I₁ b))))).det ^ T.k / χ (r' ⟨_, relation_mem_top_algebra G' I₁⟩) :=
    ⟨_, rfl⟩
  have key : ∀ {c I D}, DualDerivationBasis p r c I D → ∀ I', θ * χ (r' ⟨_, relation_mem_top_algebra G' I'⟩) =
      r ⟨_, relation_mem_top_algebra G I⟩ * (of fun i b => D i (χ (r' (projective_filtration_family m' V (I' b))))).det ^ T.k := fun {c I D} d I' => by
    have a := differential_span_of_derivation_stability d (.id κ) D₀ fun b => χ (r' (projective_filtration_family m' V (I' b)))
    simp only [RingHom.id_apply] at a
    rw [d₁.jac I' ⟨_, relation_mem_top_algebra G' I₁⟩ _ rfl rfl, d₀.jac I ⟨_, relation_mem_top_algebra G I₀⟩ _ rfl rfl, mul_assoc, ← mul_pow, ← a, differential_span_of_derivation_stability d₁ χ D₀, map_mul,
      ← mul_assoc, e₀, div_mul_cancel₀ _ j₁, map_pow, mul_pow, mul_assoc]
  have h_loc_23986 : bidegree_component_1 r 0 θ := e₀ ▸ bidegree_component_div (bidegree_component_mul (bidegree_component_of_ideal_tuple (transpose_mul_symplectic_form I₀)) (zero_mul T.k ▸ bidegree_pow (bidegree_zero_det fun i b =>
    derivation_lowers_bidegree d₀ G R hc₀ h₀ (g.1 _) i) T.k)) (bidegree_component_map R g (bidegree_component_of_ideal_tuple (transpose_mul_symplectic_form I₁)))
  refine ⟨θ, ?_, h_loc_23986, fun j => matrix_specialization_of_nonzero_coord G R cp (bidegree_component_mul h_loc_23986 (g.1 j)) fun c hc I => (galois_valuation_estimate T m m V p κ κ r r G G R R c hc I _ rfl _
    fun O o u f => ?_).elim fun N a => ⟨_, a⟩⟩
  · choose u hu using fun b => field_range_filtration_iff_surjective.1 g.2.1 (r (projective_filtration_family m V (I₀ b)))
    have := differential_span_of_derivation_stability d₁ χ D₀ u
    simp only [hu, d₀.dual, det_one] at this
    exact e₀ ▸ div_ne_zero (mul_ne_zero j₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one this.symm))) j₁
  obtain ⟨D, d⟩ := valuation_polynomial_reduction_1 c hc I (is_unit_at_iff_valuation_eq_one.1 u).1
  have adjoin_bound_of_polynomial_relation : ∀ i a, D i (r a) ∈ O := fun i a => (d.reg i a ⟨_, transfer_derivation_mem G c I⟩ rfl).elim fun N ⟨b, e, _⟩ =>
    cancel_nonzero_differentiable_factor (by rw [map_pow, u, one_pow]) (e ▸ o b)
  have h_loc_18743 : ∀ i, ∀ y ∈ O, D i y ∈ O := fun i y a => by
    obtain ⟨b, b', evr_100, blm_100⟩ := f y a
    have := adjoin_bound_of_polynomial_relation i b
    rw [← blm_100, Derivation.leibniz] at this
    exact cancel_nonzero_differentiable_factor evr_100 (by simpa using sub_mem this (mul_mem a (adjoin_bound_of_polynomial_relation i b')))
  rw [projective_coordinate_product G] at u
  obtain ⟨l, analytic_at_of_local_condition, l1, exists_square_decomposition_of_quartic⟩ := homogeneous_relation_matrix O (fun i => χ (r' (projective_filtration_family m' V i))) ((exists_nonzero_projective_rank R' G').imp fun _ => (_root_.map_ne_zero χ).2)
    (definable_matrix_mul_eq_one (o _) (o _) (definable_matrix_mul_eq_one (o _) (mul_mem (o _) (o _)) u).2).1
  have t0 : bidegree_component_1 r 0 _ := bidegree_component_div (bidegree_component_of_ideal_tuple (a := projective_filtration_family m V (I 0)) (m.map_zeta_ratio_inv_action _)) (g.1 l)
  generalize r (projective_filtration_family m V (I 0)) / χ (r' (projective_filtration_family m' V l)) = t at l1 exists_square_decomposition_of_quartic t0
  obtain ⟨-, -, I', -, k⟩ := valuation_ring_filtration_estimate G' h_loc_10734 χ t (fun a c => (g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim fun b e => e.2 ▸ o b) exists_square_decomposition_of_quartic l l1
  refine cancel_nonzero_differentiable_factor k ?_
  convert mul_mem (mul_mem (exists_square_decomposition_of_quartic j) (o ⟨_, relation_mem_top_algebra G I⟩)) (pow_mem (two_sided_phase_product_identity (A := of fun i b => D i (χ (r' (projective_filtration_family m' V (I' b))) * t))
    fun i b => h_loc_18743 i _ (exists_square_decomposition_of_quartic _)) T.k) using 1
  rw [det_derivatives_mul_common_factor d t0 fun b => g.1 _]
  linear_combination t ^ (T.k * (T.n + 1) + 1) * χ (r' (projective_filtration_family m' V j)) * key d I'

end finite_scale_index.IntegralValuations.P
