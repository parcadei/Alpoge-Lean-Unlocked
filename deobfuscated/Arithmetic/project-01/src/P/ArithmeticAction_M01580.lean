import P.ExistsUniformValuationBoundOfIsAlgebra_M87700
import P.MapPowAndAevalOfMapMulRight_M86568
import P.MulHeightAlgebraMapEqPowFinrank_M97642

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finite_coordinate_space K N)}
open Height
variable [NumberField K] [NumberField L] {ι κ : Type} [Fintype ι] [Fintype κ] {U V : ℝ}

def lie_hom_of_commutator (x : ι → K) : ℝ := logHeight x / finrank ℚ K
theorem height_eq_of_complex_coordinates_eq (x : finite_coordinate_space K N) : ht x = lie_hom_of_commutator x := rfl
theorem number_field_finrank_pos (K : Type) [Field K] [NumberField K] : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
theorem integer_invariant_nonneg (x : ι → K) : 0 ≤ lie_hom_of_commutator x := div_nonneg (logHeight_nonneg x) (number_field_finrank_pos K).le
theorem commutator_map_smul (x : ι → K) {c : K} (h : c ≠ 0) : lie_hom_of_commutator (c • x) = lie_hom_of_commutator x := by rw [lie_hom_of_commutator, logHeight_smul_eq_logHeight x h, lie_hom_of_commutator]
theorem commutator_height_pow_le (x : ι → K) (n : ℕ) : lie_hom_of_commutator (x ^ n) = n * lie_hom_of_commutator x := by rw [lie_hom_of_commutator, logHeight_pow, mul_div_assoc, lie_hom_of_commutator]
theorem map_ad_intertwiner (s : K →+* L) (x : ι → K) : lie_hom_of_commutator (s ∘ x) = lie_hom_of_commutator x := by
  rw [lie_hom_of_commutator, lie_hom_of_commutator, div_eq_div_iff (number_field_finrank_pos L).ne' (number_field_finrank_pos K).ne', mul_comm, mul_comm (logHeight x)]
  exact NumberFieldPolynomials_1.M.free_graded_generators K L ι s x
theorem lie_hom_map_zero : lie_hom_of_commutator (0 : ι → K) = 0 := by rw [lie_hom_of_commutator, logHeight_zero, zero_div]
theorem height_prod_le_add (x : ι → K) (y : κ → K) : lie_hom_of_commutator (fun a : ι × κ => x a.1 * y a.2) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  have z := add_nonneg (integer_invariant_nonneg x) (integer_invariant_nonneg y)
  obtain rfl | a := eq_or_ne x 0
  · simp only [Pi.zero_apply, zero_mul]; exact lie_hom_map_zero.trans_le z
  obtain rfl | b := eq_or_ne y 0
  · simp only [Pi.zero_apply, mul_zero]; exact lie_hom_map_zero.trans_le z
  rw [lie_hom_of_commutator, logHeight_fun_mul_eq a b, add_div]; rfl
theorem commutator_bound_of_eq_or_neg {x : ι → K} {y : κ → K} (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : lie_hom_of_commutator y ≤ lie_hom_of_commutator x := by
  have : ∀ a, ∃ s : Fin 2 × ι ⊕ Unit, y a = Sum.elim (fun p => ![-1, 1] p.1 * x p.2) (0 : Unit → K) s := fun a => by
    rcases h a with h | ⟨b, h | h⟩
    exacts [⟨.inr (), h⟩, ⟨.inl (1, b), by simpa using h⟩, ⟨.inl (0, b), by simpa using h⟩]
  choose g hg using this
  have := height_prod_le_add ![-1, 1] x
  rw [show lie_hom_of_commutator ![(-1 : K), 1] = 0 by rw [lie_hom_of_commutator, ← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one, zero_div],
    zero_add] at this
  rw [show y = _ ∘ g from funext hg]
  exact (div_le_div_of_nonneg_right ((logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq _).le) (number_field_finrank_pos K).le).trans this
theorem linear_combination_height_le [Nonempty κ] (A : ι × κ → K) (x : κ → K) :
    lie_hom_of_commutator (fun j => ∑ i, A (j, i) * x i) ≤ Fintype.card κ + lie_hom_of_commutator A + lie_hom_of_commutator x := by
  have := logHeight_linearMap_apply_le A x
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] at this
  rw [lie_hom_of_commutator, lie_hom_of_commutator, lie_hom_of_commutator, add_assoc, ← add_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀' (number_field_finrank_pos K)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (Fintype.card κ))) (number_field_finrank_pos K).le]
theorem small {ρ W : Type} [AddCommGroup W] [Module K W] (R : ρ → κ → K) {J : ℝ} (complex_block_matrix : 0 ≤ J) (hR : ∀ i, lie_hom_of_commutator (R i) ≤ J)
    (φ : (κ → K) →ₗ[K] W) (h : ∃ v, φ v ≠ 0 ∧ ∀ i, R i ⬝ᵥ v = 0) :
    ∃ v, φ v ≠ 0 ∧ (∀ i, R i ⬝ᵥ v = 0) ∧ lie_hom_of_commutator v ≤ Fintype.card κ * J + Fintype.card κ ^ 2 := by
  classical
  obtain ⟨v, ⟨v1, v2⟩, exi_136⟩ := (measure fun v : κ → K => (Finset.univ.filter fun a => v a ≠ 0).card).wf.has_min _ h
  obtain ⟨w, wei_121, tez_100, twm_100⟩ := NumberFieldPolynomials_1.exists_small_kernel_vector_3 (Sum.elim R fun a : {a // v a = 0} => Pi.single a.1 1) (J * finrank ℚ K)
    (mul_nonneg complex_block_matrix (number_field_finrank_pos K).le) (by
      rintro (i | a) <;> refine (div_le_iff₀ (number_field_finrank_pos K)).1 ?_
      · exact hR i
      · refine le_trans (commutator_bound_of_eq_or_neg (x := (0 : Unit → K) ^ 0) fun b => ?_) (by rwa [commutator_height_pow_le, Nat.cast_zero, zero_mul])
        by_cases c : b = a <;> simp [c])
    ⟨v, fun z => v1 (by rw [z, map_zero]), by rintro (i | a); exacts [v2 i, by simp [a.2]]⟩
  have analytic_tensor_entry : ∀ a, v a = 0 → w a = 0 := fun a z => by simpa using tez_100 (.inr ⟨a, z⟩)
  refine ⟨w, fun z => ?_, fun i => tez_100 (.inl i), ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 wei_121
    replace ha : w a ≠ 0 := ha
    refine exi_136 (v - (v a / w a) • w) ⟨by rwa [map_sub, map_smul, z, smul_zero, sub_zero], fun i => by
      rw [dotProduct_sub, dotProduct_smul, v2, show R i ⬝ᵥ w = 0 from tez_100 (.inl i), smul_zero, sub_zero]⟩
      (Finset.card_lt_card ⟨fun b => ?_, fun c => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mt fun c => by simp [c, analytic_tensor_entry b c]
    · simpa [ha] using c (Finset.mem_filter.2 ⟨Finset.mem_univ a, mt (analytic_tensor_entry a) ha⟩)
  · have : Real.log ((Fintype.card κ).factorial : ℝ) ≤ Fintype.card κ ^ 2 :=
      (Real.log_le_log (by positivity) (show _ ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ by
        exact_mod_cast Nat.factorial_le_pow _)).trans (by
        rw [Real.log_pow, sq]
        exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [lie_hom_of_commutator, div_le_iff₀ (number_field_finrank_pos K)]
    nlinarith [number_field_finrank_pos K]
def exi_136 (K : Type) [Field K] (N m : ℕ) (μ : Fin (N + 1) → Fin (m + 1)) : EmbeddingParameters K N :=
  if ∑ i, (μ i : ℕ) = m then ∏ i, MvPolynomial.X i ^ (μ i : ℕ) else 0
omit [NumberField K] in
theorem homogeneous_of_evaluation_scheme (μ) : (exi_136 K N m μ).IsHomogeneous m := by
  unfold exi_136
  split_ifs with h
  · have := IsHomogeneous.prod (R := K) Finset.univ _ _ fun i _ => isHomogeneous_X_pow i (μ i : ℕ)
    rwa [h] at this
  · exact isHomogeneous_zero _ _ _
omit [NumberField K] in
theorem exists_homogeneous_monomial_expansion {G : EmbeddingParameters K N} (h : G.IsHomogeneous m) : ∃ c : _ → K, ∑ μ, c μ • exi_136 K N m μ = G := by
  rw [← Submodule.mem_span_range_iff_exists_fun, G.as_sum]
  refine Submodule.sum_mem _ fun ν z => ?_
  have d : ν.degree = m := by_contra fun w => mem_support_iff.1 z (h.coeff_eq_zero w)
  rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (d ▸ ν.le_degree i)⟩,
    if_pos (ν.degree_eq_sum.symm.trans d)⟩)
theorem monomial_height_le_1 (x : finite_coordinate_space K N) (h : x ≠ 0) : lie_hom_of_commutator (fun μ => eval x (exi_136 K N m μ)) ≤ m * ht x := by
  have := logHeight_fun_prod_eq (K := K) (α := Fin m) (ι := fun _ => Fin (N + 1)) (x := fun _ => x) fun _ => h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [ht, ← mul_div_assoc, ← this]
  refine commutator_bound_of_eq_or_neg fun μ => ?_
  unfold exi_136
  split_ifs with c
  · let j : Fin m ≃ Σ i, Fin (μ i) := Fintype.equivOfCardEq (by simp [c])
    refine .inr ⟨fun a => (j a).1, .inl ?_⟩
    rw [j.prod_comp fun p => x p.1, Fintype.prod_sigma]
    simp
  · exact .inl (map_zero _)
def siegel_lattice_integrality (y : finite_coordinate_space K N) (b : κ → K) (i j : Fin (N + 1)) (q : Fin (N + 1) × κ) : K :=
  ((if q.1 = j then y i else 0) - if q.1 = i then y j else 0) * b q.2
omit [NumberField K] in
theorem minor_dot_product (y : finite_coordinate_space K N) (b : κ → K) (i j c) :
    siegel_lattice_integrality y b i j ⬝ᵥ c = y i * ∑ a, c (j, a) * b a - y j * ∑ a, c (i, a) * b a := by
  simp only [siegel_lattice_integrality, dotProduct, Fintype.sum_prod_type_right, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc, mul_comm (b _)]
theorem siegel_integrality_height_le (y : finite_coordinate_space K N) (b : κ → K) (i j) : lie_hom_of_commutator (siegel_lattice_integrality y b i j) ≤ ht y + lie_hom_of_commutator b :=
  (height_prod_le_add (fun l => (if l = j then y i else 0) - if l = i then y j else 0) b).trans (add_le_add_left (commutator_bound_of_eq_or_neg fun l => by
    split_ifs with a b b
    exacts [.inl (by rw [← a, ← b, sub_self]), .inr ⟨_, .inl (sub_zero _)⟩, .inr ⟨_, .inr (zero_sub _)⟩,
      .inl (sub_self _)]) _)
theorem rel (t : DifferentialLieComparison K N m) (B : κ → EmbeddingParameters K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : GeneralPosition_1 (2 * m) X) {J : ℝ} (complex_block_matrix : 0 ≤ J)
    (h : ∀ x ∈ X, ht (t.arithmeticAction_1 x) + lie_hom_of_commutator (fun a => eval x (B a)) ≤ J) : ∃ (c : Fin (N + 1) × κ → K) (r : K), r ≠ 0 ∧
      (∀ i, ∑ a, c (i, a) • B a = C r * t.F i) ∧
      lie_hom_of_commutator c ≤ ((N + 1) * Fintype.card κ) * J + ((N + 1) * Fintype.card κ) ^ 2 := by
  classical
  let φ : (Fin (N + 1) × κ → K) →ₗ[K] Fin (N + 1) → EmbeddingParameters K N :=
    .pi fun i => Fintype.linearCombination K B ∘ₗ LinearMap.funLeft K K (Prod.mk i)
  have hφ : ∀ c i, φ c i = ∑ a, c (i, a) • B a := fun c i => Fintype.linearCombination_apply _ _ _
  let R := fun p : X × Fin (N + 1) × Fin (N + 1) => siegel_lattice_integrality (t.arithmeticAction_1 p.1) (fun a => eval p.1.1 (B a)) p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = t.arithmeticAction_1 p.1 p.2.1 * eval p.1.1 (φ c p.2.2) - t.arithmeticAction_1 p.1 p.2.2 * eval p.1.1 (φ c p.2.1) :=
    fun p c => by simp only [R, minor_dot_product, hφ, map_sum, smul_eval]
  choose c hc using s
  have e : φ (fun q => c q.1 q.2) = t.F := funext fun i => (hφ _ i).trans (hc i)
  obtain ⟨v, v1, v2, v3⟩ := small R complex_block_matrix (fun p => (siegel_integrality_height_le _ _ _ _).trans (h _ p.1.2)) φ
    ⟨_, fun z => t.arithmetic_action_ne_zero one_ne_zero (funext fun i => by rw [DifferentialLieComparison.arithmeticAction_1, ← e, z]; exact map_zero _), fun p => by
      rw [hR, e]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨r, hr⟩ := t.exists_scalar_of_cross_mul_eq (G := φ v) (fun i => hφ v i ▸ IsHomogeneous.sum _ _ _ fun a _ =>
    (homogeneousSubmodule _ K m).smul_mem _ (hB a)) g fun x y i j =>
      sub_eq_zero.1 ((hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  exact ⟨v, r, fun z => v1 (funext fun i => by simp [hr, z]), fun i => (hφ v i).symm.trans (hr i), by simpa using v3⟩
theorem general_position_estimate [Nonempty κ] (t : DifferentialLieComparison K N m) (B : κ → EmbeddingParameters K N) (hB : ∀ a, (B a).IsHomogeneous m)
    (s : ∀ i, ∃ c : κ → K, ∑ a, c a • B a = t.F i) (g : GeneralPosition_1 (2 * m) X) {J n : ℝ} (complex_block_matrix : 0 ≤ J)
    (hn : (N + 1) * Fintype.card κ ≤ n) (h : ∀ x ∈ X, ht (t.arithmeticAction_1 x) + lie_hom_of_commutator (fun a => eval x (B a)) ≤ J) (z : finite_coordinate_space K N) :
    ht (t.arithmeticAction_1 z) ≤ lie_hom_of_commutator (fun a => eval z (B a)) + (n * J + 2 * n ^ 2) := by
  obtain ⟨c, r, tendsto_inv_pow_at_top_zero, a, b⟩ := rel t B hB s g complex_block_matrix h
  have := linear_combination_height_le c fun a => eval z (B a)
  rw [show (fun j => ∑ i, c (j, i) * eval z (B i)) = r • t.arithmeticAction_1 z from funext fun j => by
    simpa [smul_eval, DifferentialLieComparison.arithmeticAction_1] using congrArg (eval z) (a j), commutator_map_smul _ tendsto_inv_pow_at_top_zero] at this
  have shifted_commutator_sandwich_eq_zero : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have mul_106 : (Fintype.card κ : ℝ) ≤ (N + 1) * Fintype.card κ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  generalize ((N : ℝ) + 1) * Fintype.card κ = w at *
  rw [height_eq_of_complex_coordinates_eq]
  nlinarith
def algebraic_relation_of_cofinite_specializations (N e : ℕ) : ℕ := 4 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2
theorem wit_100.arithmeticAction_1 {f : DifferentialLieComparison K N e} (h : f.PrimitiveElementPresentation X Y) (b : wit_100 V Y) : ∀ x ∈ X, ht (f.arithmeticAction_1 x) ≤ V := fun x y =>
  let ⟨_, c0, z⟩ := h x y
  (commutator_map_smul _ c0).symm.trans_le (b _ z).2
theorem weighted_sum_bound_1 {J : ℝ} (threshold_subspace_1 : 0 ≤ U) (h : J ≤ 2 * (e + 1) * U) :
    ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) * J + 2 * ((N + 1) ^ 2 * (e + 1) ^ (N + 1)) ^ 2 ≤ algebraic_relation_of_cofinite_specializations N e * (U + 1) := by
  have a : (1 : ℝ) ≤ e + 1 := le_add_of_nonneg_left (by positivity)
  have b : (e : ℝ) + 1 ≤ (N + 1) ^ 2 * (e + 1) ^ (N + 1) := (le_self_pow₀ a N.succ_ne_zero).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)))
  rw [algebraic_relation_of_cofinite_specializations]
  push_cast
  generalize ((N : ℝ) + 1) ^ 2 * (e + 1) ^ (N + 1) = n at *
  nlinarith [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b zero_le_two) threshold_subspace_1))
    (zero_le_one.trans (a.trans b)), mul_nonneg (sq_nonneg n) threshold_subspace_1]
theorem wit_100.nonneg_of_invariant_approximation (g : GeneralPosition_1 k X) (a : wit_100 U X) : 0 ≤ U :=
  let ⟨x, y, _⟩ := g.ex (uniform_polynomial_criterion_transfer_1 fun _ _ => trivial)
  (integer_invariant_nonneg x).trans (a x y).2
theorem height_action_le {f : DifferentialLieComparison K N e} (h : f.PrimitiveElementPresentation X Y) (g : GeneralPosition_1 (2 * e) X) (a : wit_100 U X) (b : wit_100 U Y) {z : finite_coordinate_space K N}
    (z0 : z ≠ 0) : ht (f.arithmeticAction_1 z) ≤ e * ht z + algebraic_relation_of_cofinite_specializations N e * (U + 1) := by
  have threshold_subspace_1 := a.nonneg_of_invariant_approximation g
  have is_compatible_lie_extension := N.cast_nonneg (α := ℝ)
  have e0 := e.cast_nonneg (α := ℝ)
  refine (general_position_estimate f (exi_136 K N e) homogeneous_of_evaluation_scheme (fun i => exists_homogeneous_monomial_expansion (f.hom i)) g (J := U + e * U) (by positivity) ?_ (fun x y =>
    add_le_add (b.arithmeticAction_1 h x y) ((monomial_height_le_1 x (a x y).1).trans (mul_le_mul_of_nonneg_left (a x y).2 e0))) z).trans
    (add_le_add (monomial_height_le_1 z z0) (weighted_sum_bound_1 threshold_subspace_1 (by nlinarith [mul_nonneg e0 threshold_subspace_1])))
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  gcongr
  nlinarith
theorem height_le_of_homogeneous_decomposition {f : DifferentialLieComparison K N e} (exists_homogeneous_decomposition_2 : ∀ i, MvPolynomial.X i ^ (m + e) ∈ Ideal.span (Set.range f.F)) (h : f.PrimitiveElementPresentation X Y)
    (g : GeneralPosition_1 (2 * (m + e)) X) (a : wit_100 U X) (b : wit_100 U Y) {z : finite_coordinate_space K N} (z0 : z ≠ 0) :
    e * ht z ≤ ht (f.arithmeticAction_1 z) + algebraic_relation_of_cofinite_specializations N (m + e) * (U + 1) := by
  have threshold_subspace_1 := a.nonneg_of_invariant_approximation g
  have e0 := e.cast_nonneg (α := ℝ)
  have k : ∀ x : finite_coordinate_space K N, x ≠ 0 → lie_hom_of_commutator (fun p : _ × Fin (N + 1) => eval x (exi_136 K N m p.1 * f.F p.2)) ≤
      m * ht x + ht (f.arithmeticAction_1 x) := fun x y => by
    simp only [map_mul]
    exact (height_prod_le_add (fun μ => eval x (exi_136 K N m μ)) (f.arithmeticAction_1 x)).trans (add_le_add_left (monomial_height_le_1 x y) _)
  have := general_position_estimate (DifferentialLieComparison.exists_uniform_valuation_bound_of_is_algebraic K N (m + e)) _ (fun p : _ × Fin (N + 1) => (homogeneous_of_evaluation_scheme p.1).mul (f.hom p.2)) (fun i => by
      obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_homogeneous_span_coefficients_1 f.hom (isHomogeneous_X_pow i _) (exists_homogeneous_decomposition_2 i)
      choose c hc using fun j => exists_homogeneous_monomial_expansion (bracket_quadratic_form_le j)
      refine ⟨fun p => c p.2 p.1, Eq.trans ?_ definable_formula_exists_arrays⟩
      simp only [Fintype.sum_prod_type_right, ← hc, Finset.sum_mul, smul_mul_assoc])
    g (J := (m + e : ℕ) * U + (m * U + U)) (by positivity) ?_ (fun x y => add_le_add (by
      rw [DifferentialLieComparison.power_action_apply, height_eq_of_complex_coordinates_eq, commutator_height_pow_le]
      exact mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) ((k x (a x y).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left (a x y).2 (by positivity)) (b.arithmeticAction_1 h x y)))) z |>.trans
    (add_le_add (k z z0) (weighted_sum_bound_1 (N := N) (e := m + e) threshold_subspace_1 (by push_cast; nlinarith [mul_nonneg e0 threshold_subspace_1])))
  · rw [DifferentialLieComparison.power_action_apply, height_eq_of_complex_coordinates_eq, commutator_height_pow_le, ← height_eq_of_complex_coordinates_eq, Nat.cast_add] at this
    linarith
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_comm (_ ^ _) ((N : ℝ) + 1), ← mul_assoc, ← sq]
    gcongr
    linarith
theorem wit_100.map (a : wit_100 U X) (s : K →+* L) : wit_100 U ((s ∘ ·) '' X) := by
  rintro _ ⟨x, y, rfl⟩
  exact ⟨fun z => (a x y).1 (funext fun i => (map_eq_zero s).1 (congrFun z i)), (map_ad_intertwiner s x).trans_le (a x y).2⟩
theorem height_mul_vec_le {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (a : wit_100 U X) (z : finite_coordinate_space K N) :
    ht (u.1 *ᵥ z) ≤ ht z + 2 * (N + 1) ^ 4 * (U + 1) := by
  let S := {x ∈ X | ht (u.1 *ᵥ x) ≤ 0}
  have one : lie_hom_of_commutator ((0 : Unit → K) ^ 0) ≤ 0 := by rw [commutator_height_pow_le, Nat.cast_zero, zero_mul]
  have fr : Frame ((u.1 *ᵥ ·) '' S) := ⟨h.1.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((commutator_bound_of_eq_or_neg fun _ => .inr ⟨(), .inl (by simp)⟩).trans one)⟩, y.2⟩,
    fun i => (h.2 i).imp fun c w => ⟨w.1, w.2.imp fun x y => ⟨⟨y.1, (congrArg ht y.2).trans_le
      ((commutator_bound_of_eq_or_neg fun b => by by_cases n : b = i <;> simp [n]).trans ((commutator_map_smul _ w.1).trans_le one))⟩, y.2⟩⟩⟩
  have threshold_subspace_1 : 0 ≤ U := h.1.elim fun x y => (integer_invariant_nonneg x).trans (a x y.1).2
  let R := fun p : S × Fin (N + 1) × Fin (N + 1) => siegel_lattice_integrality (u.1 *ᵥ p.1.1) p.1.1 p.2.1 p.2.2
  have hR : ∀ p c, R p ⬝ᵥ c = (u.1 *ᵥ p.1.1) p.2.1 * (of (Function.curry c) *ᵥ p.1.1) p.2.2 -
      (u.1 *ᵥ p.1.1) p.2.2 * (of (Function.curry c) *ᵥ p.1.1) p.2.1 := fun p c => minor_dot_product _ _ _ _ _
  obtain ⟨v, v1, v2, v3⟩ := small R threshold_subspace_1 (fun p => (siegel_integrality_height_le _ _ _ _).trans
    ((add_le_add p.1.2.2 (a _ p.1.2.1).2).trans_eq (zero_add _))) LinearMap.id
    ⟨fun q => u.1 q.1 q.2, fun w => u.ne_zero (Matrix.ext fun i j => congrFun w (i, j)), fun p => by
      rw [hR]; exact sub_eq_zero.2 (mul_comm _ _)⟩
  obtain ⟨t, ht'⟩ := fr.scalar_of_frame_preserved (RingHom.id K) (RingHom.id K) (A := of (Function.curry v) * u⁻¹.1) (by
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (DifferentialLieComparison.linear_action_eq_mul_vec u x ▸ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials u).arithmetic_action_ne_zero (a x y.1).1)
    replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
    refine ⟨(of (Function.curry v) *ᵥ x) i / (u.1 *ᵥ x) i, funext fun j => ?_⟩
    change (_ *ᵥ u.1 *ᵥ x) j = _ * (u.1 *ᵥ x) j
    rw [mulVec_mulVec, Units.inv_mul_cancel_right, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination (hR (⟨x, y⟩, i, j) v).symm.trans (v2 _))
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, one_mul] at ht'
  have := linear_combination_height_le v z
  rw [show (fun j => ∑ i, v (j, i) * z i) = t • u.1 *ᵥ z from (congrArg (· *ᵥ z) ht').trans (smul_mulVec _ _ _),
    commutator_map_smul _ fun w => v1 (funext fun q => by simpa [w] using congrFun₂ ht' q.1 q.2)] at this
  simp only [Fintype.card_prod, Fintype.card_fin] at v3 this
  push_cast at v3 this
  have n1 : (1 : ℝ) ≤ N + 1 := le_add_of_nonneg_left N.cast_nonneg
  have power_growth_estimate_of_le_pow := le_self_pow₀ n1 four_ne_zero
  have polynomial_bound_by_sixth_power := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ n1 (by norm_num : 2 ≤ 4)) threshold_subspace_1
  rw [height_eq_of_complex_coordinates_eq, height_eq_of_complex_coordinates_eq]
  nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans n1) 4) threshold_subspace_1]

end AlgebraicCoordinates_1
