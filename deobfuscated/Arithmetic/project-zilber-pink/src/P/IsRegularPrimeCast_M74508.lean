import P.GeneratedFunctionAlgebra_M18246
import P.ExistsValuationAdaptedCoordinates_M57549

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.analytic_slice_decomposition
open Matrix MvPowerSeries RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.analytic_slice_decomposition
open W (BoundedAlgebraicInteger)
open W.IntegralLinearIndependence (mono exists_bounded_local_ideal_expansion tendsto_of_flat_valuation_transfer mul root_weight_of_positive_form witt_filtration_finset_prod polynomial_expression_bound_map_of_monomials integral_linear_independence exists_independent_subfamily_span_eq)
open PolynomialMethods (A ContainsSpecialLinear_1)
open PolynomialMethods.ArithmeticPolynomial_4 (exists_uniform_number_field_bound twice_bound_le_successor monotone_stage exists_exponential_counting_parameters norm_sub_sq_le n746359 eventually_cubic_difference_relation)

section
variable (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β]
def is_regular_prime_cast : ℕ := Fintype.card ρ + (Fintype.card ρ * (Fintype.card (ρ × β) + Fintype.card ρ) + Fintype.card (ρ × α))
def submodule_rank_bound : ℕ := Fintype.card (Option α) * (is_regular_prime_cast ρ (Option α) β + Fintype.card (Option α))
theorem number_field_matrix_bound_of_finite : ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, tangent_size B (M i j)) → (∀ i j, tangent_size B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, BoundedAlgebraicInteger (is_regular_prime_cast ρ α β * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  rw [is_regular_prime_cast]
  set r := Fintype.card ρ with hr
  intro B M M' vector_submodule_of_matrix h h'
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', h_loc_19278, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := integral_linear_independence β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, h_loc_19278, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, BoundedAlgebraicInteger (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v wed_100 => by
    induction wed_100 using Submodule.span_induction with
    | mem v wed_100 => exact h v wed_100
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => exists_bounded_local_ideal_expansion⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, wed_100, e⟩ := row i
    have := polynomial_expression_bound_map_of_monomials (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (wed_100.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have tendsto_inv_pow_at_top_zero : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left vector_submodule_of_matrix tendsto_inv_pow_at_top_zero, mul_le_mul_of_nonneg_left vector_submodule_of_matrix (mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)]
  · obtain ⟨v, wed_100, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, wed_100.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine h_loc_3617 (sp S _ (fun v wed_100 => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, wed_100, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact h_mem_2215.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)
theorem tangent_size_of_matrix_graph : ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, tangent_size B (M i j)) → (∀ i j, tangent_size B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, tangent_size (submodule_rank_bound ρ α β * B) (x i) := by
  have h := number_field_matrix_bound_of_finite ρ (Option α) β
  rw [submodule_rank_bound]
  generalize is_regular_prime_cast ρ (Option α) β = K at h ⊢
  set r := Fintype.card (Option α)
  intro B M M' x vector_submodule_of_matrix a b c i
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := h B M M' vector_submodule_of_matrix a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := exists_independent_subfamily_span_eq (j := none) (integral_linear_independence _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((exists_square_decomposition_of_quartic _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine algebra_bound_mono ⟨_, v0, v2 none, (c v).1 ((exists_square_decomposition_of_quartic v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left vector_submodule_of_matrix (mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)]
variable {ρ α β}
theorem index_le_cube_1 {t : ℕ} (a : Fintype.card ρ ≤ t) (b : Fintype.card α ≤ t) (c : Fintype.card β ≤ t) : is_regular_prime_cast ρ α β ≤ (t + 1) ^ 3 := by
  have := Nat.mul_le_mul a (Nat.add_le_add (Nat.mul_le_mul a c) a)
  have := Nat.mul_le_mul a b
  simp only [is_regular_prime_cast, Fintype.card_prod]
  nlinarith
end
theorem frame_kernel_card_bound (s : HomogeneousMonomialCircuit) {d R : ℕ} (b : ContainsSpecialLinear_1 R) (n : s.s.N ≤ R) (l : d ≤ R) :
    is_regular_prime_cast (frame_kernel_comparison s d) (Fin s.s.N) (Fin d × ideal_tuple_condition d) ≤ A 1 R ∧ submodule_rank_bound (frame_kernel_comparison s d ⊕ frame_kernel_comparison s d) (Fin s.s.N) (Fin d × ideal_tuple_condition d) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, -, add_le_mul_add_div⟩ := n746359 b
  have c1 : Fintype.card (ideal_tuple_condition d) ≤ 2 ^ R ^ 3 := (Fintype.card_le_of_injective (fun ν i => (⟨ν.1 i, (Finsupp.le_degree i _).trans_lt ν.2⟩ : Fin 3))
    fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans (by simpa using norm_sub_sq_le b (by omega) (by omega))
  have n1 := (exists_exponential_counting_parameters b le_rfl (show 10 ≤ R ^ 3 by have := eventually_cubic_difference_relation b; omega)).trans ((Nat.le_mul_of_pos_left _ four_pos).trans add_le_mul_add_div)
  clear add_le_mul_add_div
  generalize 2 ^ R ^ 3 = u at *
  have c2 : Fintype.card (frame_kernel_comparison s d) ≤ u * u := (Fintype.card_prod _ _).trans_le
    (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le (by omega))) c1)
  have curve_point_vanishing_of_fiber_hypotheses : Fintype.card (Fin d × ideal_tuple_condition d) ≤ 2 * (u * u) := (Fintype.card_prod _ _).trans_le
    ((Nat.mul_le_mul ((Fintype.card_fin _).trans_le (show d ≤ u by omega)) c1).trans (by omega))
  have integer_ring_criterion_of_saturation : Fintype.card (Option (Fin s.s.N)) ≤ 2 * (u * u) := by rw [Fintype.card_option, Fintype.card_fin]; nlinarith
  have curve_point_bound_of_auxiliary_bounds := index_le_cube_1 ((Fintype.card_sum (α := frame_kernel_comparison s d) (β := frame_kernel_comparison s d)).trans_le (by omega)) integer_ring_criterion_of_saturation curve_point_vanishing_of_fiber_hypotheses
  replace n1 := ((Nat.pow_le_pow_left (show 2 * (u * u) + 1 ≤ (2 * u + 3) ^ 2 by nlinarith) 5).trans_eq (pow_mul _ _ _).symm).trans n1
  replace c2 := c2.trans (Nat.le_mul_of_pos_left _ two_pos)
  generalize 2 * (u * u) = t at *
  exact ⟨((index_le_cube_1 c2 (by rw [Fintype.card_option] at integer_ring_criterion_of_saturation; omega) curve_point_vanishing_of_fiber_hypotheses).trans (Nat.pow_le_pow_right t.succ_pos (by omega))).trans n1,
    ((Nat.mul_le_mul integer_ring_criterion_of_saturation (Nat.add_le_add curve_point_bound_of_auxiliary_bounds integer_ring_criterion_of_saturation)).trans (by ring_nf; omega)).trans n1⟩
theorem arithmetic_prime_condition_1 : PolynomialMethods.ArithmeticPolynomial_4.prime_distribution_condition_14 := fun s R b cont_diff_at_smul_fderiv_apply hs => by
  have hc := fun d => exists_uniform_number_field_bound s d R b cont_diff_at_smul_fderiv_apply
  have hK := fun d => number_field_matrix_bound_of_finite (frame_kernel_comparison s d) (Fin s.s.N) (Fin d × ideal_tuple_condition d)
  have hK' := fun d => tangent_size_of_matrix_graph (frame_kernel_comparison s d ⊕ frame_kernel_comparison s d) (Fin s.s.N) (Fin d × ideal_tuple_condition d)
  refine ⟨A 3 R, monotone_stage R (by omega), fun X Λ q W Z log_product_ratio_le_matrix_bound hq hW int_109 h0 inj f hW' => ?_⟩
  have n1 := frame_kernel_card_bound s b cont_diff_at_smul_fderiv_apply.1 (d := det_linear_evaluations_eq_det_mul_det s Λ) (((Finite.card_subtype_le _).trans (Nat.card_fin _).le).trans cont_diff_at_smul_fderiv_apply.1)
  have power_growth_estimate_of_le_pow : 2 * A 1 R ≤ A 3 R := (twice_bound_le_successor 1 R).trans (monotone_stage R (by omega))
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ X := by linarith
  have norm_sq_mul_pow_le_sum_of_squares : ∀ k : ℕ, A 1 R + k ≤ A 3 R → k * X ^ A 1 R ≤ X ^ A 3 R := fun k h => by
    linarith [exists_uniform_valuation_bound_of_is_algebraic log_product_ratio_le_matrix_bound k (A 1 R), pow_le_pow_right₀ exists_minor_with_bounded_coordinates_1 h]
  have t1 := fun a c => finite_comparison_change_basis (a := a) (c := c) hq hW (polynomial_subspace_top_1 int_109) f
  have t2 := fun b => mem_automorphy_submodule_iff (b := b) rfl int_109 inj fun i => (h0 i).2
  obtain ⟨tez_100, twm_100⟩ := hc _ X W log_product_ratio_le_matrix_bound hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := hK _ _ _ _ (one_le_pow₀ exists_minor_with_bounded_coordinates_1) tez_100 twm_100
    refine ⟨L, fun i j => tangent_size_of_bounded_integer (mono (l1 i j) (norm_sq_mul_pow_le_sum_of_squares _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← exists_square_decomposition_of_quartic, ← comparison_iff_matrix_equation, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (comparison_of_equivalent_coefficients c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hc _ X Z log_product_ratio_le_matrix_bound hZ'
  have q0 : tangent_size (X ^ A 1 R) 0 := tangent_size_of_bounded_integer exists_bounded_local_ideal_expansion (by positivity)
  refine algebra_bound_mono (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ exists_minor_with_bounded_coordinates_1) ?_ ?_ (fun u => ?_) i) (norm_sq_mul_pow_le_sum_of_squares _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [tez_100 _ _, q0, q0, map_zeta_ratio_inv_action _ _]
  · rintro (r | r) a
    exacts [twm_100 _ _, determinant_product_equations_of_fintype _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← comparison_iff_matrix_equation]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => frobenius_lift_approximation rfl int_109 inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (comparison_of_equivalent_coefficients c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end finite_scale_index.PadicLieComparison.analytic_slice_decomposition
