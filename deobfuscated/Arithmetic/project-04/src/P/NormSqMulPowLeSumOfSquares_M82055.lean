import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
import P.EtaleSolutionProductRatio_M43977
import P.ExistsUniformValuationBoundOfIsAlgebra_M72359
import P.ExistsMonicDivisionDegreeBound_M50957
set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuedFieldExtensions_4.C
open Set UniformBounds_1 Filter
open ValuedFieldExtensions_6 (Over)
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound)
open ValuedFieldExtensions_3.Val (Top valuation_pos_of_ne_zero)
open UniformPoints_1.ValuationIntegrality_7.W (exists_monic_division_degree_bound valuation_prod_mul_det_le)
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ]

theorem norm_sq_mul_pow_le_sum_of_squares (z : σ → K) {a : K} (m : a ∈ Algebra.adjoin k (range z)) : ∀ᶠ c : ℕ in atTop, ∀ O, Over k O → O.valuation a ≤ ht z O ^ c := by
  induction m using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact (eventually_ne_atTop 0).mono fun c n O _ => (log_height_le_of_comparison z O i).trans (le_self_pow₀ (one_le_height z O) n)
  | algebraMap r => exact .of_forall fun c O o => ((O.valuation_le_one_iff _).2 (o r)).trans (one_le_pow₀ (one_le_height z O))
  | add x y _ _ p q => exact (p.and q).mono fun c h O o => O.valuation.map_add_le (h.1 O o) (h.2 O o)
  | mul x y _ _ p q =>
    obtain ⟨c, h⟩ := (p.and q).exists
    exact (eventually_ge_atTop (c + c)).mono fun c' l O o => by
      rw [map_mul]
      exact (mul_le_mul' (h.1 O o) (h.2 O o)).trans ((pow_add _ _ _).ge.trans (pow_le_pow_right₀ (one_le_height z O) l))

theorem mollify_support_and_fderiv {z : σ → K} (b : IsTranscendenceBasis k z) (τ : K) : ∀ᶠ c : ℕ in atTop, ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht ![τ] O ≤ ht z O ^ c := by
  obtain ⟨p, p0, e⟩ := b.isAlgebraic.isAlgebraic τ
  filter_upwards [(eventually_all_finset (Finset.range (p.natDegree + 1))).2 fun i _ => norm_sq_mul_pow_le_sum_of_squares z (p.coeff i).2] with c h
  refine ⟨p.leadingCoeff, fun q => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext q), fun O o => ?_⟩
  rcases le_total (O.valuation τ) 1 with l | l
  · exact (mul_le_of_le_one_right' (pointed_extension_bound le_rfl (by simpa using l))).trans (h _ (Finset.self_mem_range_succ _) O o)
  refine (mul_le_mul' le_rfl (pointed_extension_bound l (by simp))).trans (le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le l) p.natDegree))
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at e
  rw [mul_right_comm, ← map_pow, ← map_mul, ← O.valuation.map_neg, ← map_mul]
  refine (congrArg (fun x => O.valuation (x * τ)) e).ge.trans ?_
  rw [Finset.sum_mul]
  refine O.valuation.map_sum_le fun i n => ?_
  rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i (Finset.mem_range.2 ((Finset.mem_range.1 n).trans (Nat.lt_succ_self _))) O o) (pow_le_pow_right₀ l (Finset.mem_range.1 n))

theorem exists_common_valuation_scaling_1 {O : ValuationSubring K} {l : K} (t : Top O l) {h : σ → K} (n : ∀ i, h i ≠ 0) : ∃ B : ℕ, ∀ i, l ^ B * h i ∈ O ∧ l ^ B / h i ∈ O := by
  have : ∀ y ≠ (0 : K), ∀ᶠ B : ℕ in atTop, l ^ B / y ∈ O := fun y frame_residual => (t.2.2 y frame_residual).elim fun m q => (eventually_ge_atTop m).mono fun B a =>
    (exists_monic_division_degree_bound frame_residual).2 ((map_pow _ _ _).trans_le ((pow_le_pow_of_le_one zero_le t.2.1.le a).trans q))
  exact (eventually_all.2 fun i => ((this _ (inv_ne_zero (n i))).mono fun B a => by rwa [div_inv_eq_mul] at a).and (this _ (n i))).exists

theorem trace_span_of_paired_scalars (δ : Derivation k K K) {O : ValuationSubring K} (o : Over k O) {S : Set K} (h : ∀ a ∈ S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S) :
    ∀ a ∈ Algebra.adjoin k S, a ∈ O ∧ δ a ∈ Algebra.adjoin k S := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨o r, (δ.map_algebraMap r).symm ▸ zero_mem _⟩
  | add x y _ _ p q => exact ⟨add_mem p.1 q.1, map_add δ x y ▸ add_mem p.2 q.2⟩
  | mul x y a b p q => exact ⟨mul_mem p.1 q.1, δ.leibniz x y ▸ add_mem (mul_mem a q.2) (mul_mem b p.2)⟩

theorem fderiv_inv_apply_1 (δ : Derivation k K K) (h x : K) : h * δ x⁻¹ = -(h * δ x) * x⁻¹ ^ 2 ∧ h * δ x⁻¹ = -(h * δ x / x) * x⁻¹ ^ 1 := by
  rw [δ.leibniz_inv, smul_eq_mul]
  exact ⟨by ring, by ring⟩

theorem mat_100 {O : ValuationSubring K} {g π X : K} {m : ℕ} (p : π ≠ 0) (h : O.valuation (g * π ^ (m - m ⌈/⌉ 0) / X) ≤ O.valuation π ^ m) : g / X ∈ O := by
  rw [ceilDiv_zero, Nat.sub_zero, mul_div_right_comm, map_mul, map_pow, mul_le_iff_le_one_left (pow_pos (valuation_pos_of_ne_zero p) m)] at h
  exact (O.valuation_le_one_iff _).1 h

theorem flat {O : ValuationSubring K} {g J P : K} {m : ℕ} (j : J ≠ 0) (q : P ∈ O) (h : O.valuation g ≤ 1 * O.valuation J ^ m) : g / (J / P) ^ m ∈ O := by
  rw [div_pow, div_div_eq_mul_div, mul_div_right_comm]
  exact mul_mem ((exists_monic_division_degree_bound (pow_ne_zero m j)).2 (by rwa [map_pow, ← one_mul (_ ^ m)])) (pow_mem q m)

theorem field_condition_of_adjoint_spectrum {O : ValuationSubring K} {a f Θ X : K} {m : ℕ} (pair_eq_code_of_equality : f ≠ 0) (l : O.valuation a ≤ O.valuation f) (h : f * Θ ^ m / X ^ m ∈ O) : a / (X / Θ) ^ m ∈ O := by
  have := mul_mem ((exists_monic_division_degree_bound pair_eq_code_of_equality).2 l) h
  rwa [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ pair_eq_code_of_equality, ← div_div_eq_mul_div, ← div_pow] at this

theorem exi_138 {O : ValuationSubring K} {f : K} (pair_eq_code_of_equality : f ≠ 0) : f⁻¹ ∈ O ↔ 1 ≤ O.valuation f := by rw [← one_div, exists_monic_division_degree_bound pair_eq_code_of_equality, map_one]

variable [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
theorem bound_succ_of_transfer {u : σ → K} (h : eval_complexity_bound D u ≠ 0) (j : σ) : u j ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero j fun a => by simp [e])

variable [CharZero k] (fg : extension_valuation_condition k K) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D)
include exists_valuation_comparison_family
theorem exists_primitive_residue_multiple : ∃ (y : Fin (Fintype.card σ) → K) (θ : K), IsTranscendenceBasis k y ∧ IntermediateField.adjoin k (insert θ (range y)) = ⊤ := by
  have := exists_valuation_comparison_family.fin
  have := exists_valuation_comparison_family.coefficient_property_of_finite_expansion
  obtain ⟨θ, h⟩ := Field.exists_primitive_element (IntermediateField.adjoin k (range z)) K
  refine ⟨z ∘ (Fintype.equivFin σ).symm, θ, (isTranscendenceBasis_equiv _).2 exists_valuation_comparison_family.tb, ?_⟩
  rw [(Equiv.surjective _).range_comp, ← union_singleton, ← IntermediateField.adjoin_adjoin_left, h, IntermediateField.restrictScalars_top]
include fg
theorem pol_102 (finite_bound_of_analytic_condition : etale_solution_closure_laws) (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (d2 : valuation_minimal_transcendence_basis_criterion) {h w : σ → K} {D' : σ → Derivation k K K} (f' : OrthogonalTripotentDecomposition h D') {O : ValuationSubring K} {i : σ} (d : is_valuation_minimal k O w i)
    (eta_100 : ∀ a c, O.valuation (h a * D' a c) ≤ O.valuation c) : ∃ π, siegel_uniformization_1 O π ∧ ∀ m g, EtaleSolution D O m g 1 → O.valuation (g / (eval_complexity_bound D h / ∏ a, h a) ^ m) ≤ O.valuation π ^ m := by
  obtain ⟨bounded_complexity_of_uniform_implication, -, ⟨π, un⟩, up, -⟩ := d2 k K fg σ O w i d
  refine ⟨π, un, fun m g a => ?_⟩
  obtain ⟨eventually_eq_of_equal_invariants, ch⟩ := (exists_homogeneous_of_bounded_polynomial k K fg σ h f'.tb).2 z D exists_valuation_comparison_family
  rw [(finite_bound_of_analytic_condition k K fg σ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).2.1 _ i m g 1 (up π un) (by rwa [Function.update_self]), one_mul, ch D' f'] at a
  have r := valuation_prod_mul_det_le O (Matrix.of fun a b => D' a (Function.update w i π b)) h _ i (d2 k K fg σ O _ i (up π un)).2.1 fun a b => eta_100 a _
  rw [Function.update_self] at r
  rw [div_eq_mul_inv, ← inv_pow, map_mul, map_pow]
  refine (mul_le_mul' a le_rfl).trans ?_
  rw [← mul_pow, ← map_mul, inv_div, mul_right_comm, mul_div_cancel₀ _ eventually_eq_of_equal_invariants]
  exact pow_le_pow_left' r m

theorem etale_solution_of_coarsening (exists_chart_for_parameter_fiber : valuation_subring_cover_condition) {O O₁ : ValuationSubring K} (o : Over k O) (le : O ≤ O₁) (sum_vanishes_iff_on_uniqueness_sets : ∀ b ≠ 0, O₁.valuation b < 1 → Top O b) {m : ℕ} (m0 : 0 < m) {g : K} (symmetric_shear_conjugation : g ≠ 0)
    (reg : DualDerivationBasis k O₁ → EtaleSolution D O₁ m g 1) {h : σ → K} (eventually_eq_of_equal_invariants : eval_complexity_bound D h ≠ 0) (l : O₁.valuation (g / (eval_complexity_bound D h / ∏ a, h a) ^ m) < 1) :
    ∃ (ε : K) (h : σ → K), eval_complexity_bound D h ≠ 0 ∧ Top O ε ∧ g / (ε * (eval_complexity_bound D h / ∏ a, h a)) ^ m ∈ O := by
  have nz : ∀ {h : σ → K}, eval_complexity_bound D h ≠ 0 → eval_complexity_bound D h / ∏ a, h a ≠ 0 := fun j => div_ne_zero j (Finset.prod_ne_zero_iff.2 fun a _ => bound_succ_of_transfer j a)
  by_cases q : ∃ π, siegel_uniformization_1 O₁ π
  swap
  · obtain ⟨a, a0, a1, a2⟩ := RestrictedValuations.valued_extension_condition_5.exists_linear_map_of_period_uniformization O₁ (fun π p0 p1 => by_contra fun n => q ⟨π, p0, p1, fun a b => not_lt.1 fun c => n ⟨a, b, c⟩⟩) (m + 1)
      (div_ne_zero symmetric_shear_conjugation (pow_ne_zero _ (nz eventually_eq_of_equal_invariants))) l
    refine ⟨a, h, eventually_eq_of_equal_invariants, sum_vanishes_iff_on_uniqueness_sets a a0 a1, (O.valuation_le_one_iff _).1 (sum_vanishes_iff_on_uniqueness_sets _ (div_ne_zero symmetric_shear_conjugation (pow_ne_zero _ (mul_ne_zero a0 (nz eventually_eq_of_equal_invariants)))) (lt_of_le_of_lt ?_ a1)).2.1.le⟩
    rwa [mul_pow, mul_comm, ← div_div, map_div₀, map_pow, div_le_iff₀ (pow_pos (valuation_pos_of_ne_zero a0) m), ← pow_succ']
  obtain ⟨π, p0, p1, p2⟩ := q
  have o₁ : Over k O₁ := fun c => le (o c)
  obtain ⟨u, hu, b⟩ := reg ⟨RestrictedValuations.valued_extension_condition_5.valuation_of_independent_coordinates O₁ (π := ⟨π, (O₁.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e)) ((O₁.valuation_lt_one_iff _).2 p1) fun x x0 => by
    have x0 : (x : K) ≠ 0 := fun e => x0 (Subtype.ext e)
    obtain ⟨M, c⟩ := (sum_vanishes_iff_on_uniqueness_sets π p0 p1).2.2 x x0
    exact RestrictedValuations.valued_extension_condition_5.exists_uniform_valuation_bound_of_is_algebraic O₁ p0 p2 M x x.2 ((map_pow _ _ _).ge.trans ((exists_monic_division_degree_bound x0).1 (le ((exists_monic_division_degree_bound x0).2 ((map_pow _ _ _).trans_le c))))), o₁⟩
  obtain ⟨n, e, h, δ, c, he, eventually_eq_of_equal_invariants, s⟩ := exists_chart_for_parameter_fiber k K fg σ z D exists_valuation_comparison_family O₁ o₁ π p0 u hu
  have e1 : ∀ j, O₁.valuation (e j) ≤ 1 := fun j => (O₁.valuation_le_one_iff _).2 (he j)
  have inverse_matrix_relations : ∏ j, e j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => c.ne.2 j
  have decode_assignment : O₁.valuation (∏ j, e j) < 1 := by
    rw [map_prod]
    refine (Finset.prod_le_one fun j _ => e1 j).lt_of_ne fun q => p1.ne ?_
    rw [c.mon.1, map_prod]
    exact Finset.prod_eq_one fun j a => by rw [map_zpow₀, (Finset.prod_eq_one_iff_of_le_one fun j _ => e1 j).1 q j a, one_zpow]
  rw [eta_100, mul_div_assoc, exists_monic_division_degree_bound (mul_ne_zero inverse_matrix_relations (nz eventually_eq_of_equal_invariants))] at s
  have x0 := pow_ne_zero m (mul_ne_zero inverse_matrix_relations (nz eventually_eq_of_equal_invariants))
  have x1 := (O₁.valuation_le_one_iff _).2 ((exists_monic_division_degree_bound x0).2 (b.trans (by rw [one_mul, map_pow]; exact pow_le_pow_left' s m)))
  rcases O.mem_or_inv_mem (g / ((∏ j, e j) * (eval_complexity_bound D h / ∏ a, h a)) ^ m) with t | t
  · exact ⟨_, h, eventually_eq_of_equal_invariants, sum_vanishes_iff_on_uniqueness_sets _ inverse_matrix_relations decode_assignment, t⟩
  refine ⟨_, h, eventually_eq_of_equal_invariants, sum_vanishes_iff_on_uniqueness_sets _ (mul_ne_zero inverse_matrix_relations (div_ne_zero symmetric_shear_conjugation x0)) (by rw [map_mul]; exact (mul_le_of_le_one_right' x1).trans_lt decode_assignment), ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  rw [mul_right_comm, mul_pow, ← div_div, pow_succ (_ / _), div_mul_cancel_right₀ (div_ne_zero symmetric_shear_conjugation x0), ← inv_pow]
  exact pow_mem t m
end UniformPoints_1.ValuedFieldExtensions_4.C
