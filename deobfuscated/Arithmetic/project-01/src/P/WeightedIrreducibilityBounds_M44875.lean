import P.AffineRelationSystem_M41489
import P.PolynomialDescentOfDehomogenization_M61552
import P.BoundedMono_M15703
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.M.ValuedPolynomialEvaluation
end ValuedPolynomialAlgebra.M.ValuedPolynomialEvaluation
namespace AlgebraicCoordinates.M.ValuedPolynomialEvaluation
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.M.ValuedPolynomialEvaluation
variable [lie_coordinate_transform]
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 ArithmeticPolynomials_5.C.PolynomialCoefficients_5
open ArithmeticPolynomials_5.C (exists_homogeneous_of_bounded_polynomial)
open Fintype (card)
noncomputable section
def WeightedIrreducibilityBounds (k j : ℕ) (U : ℝ) (a : matrix_index_space) : Prop := AlgebraicCoordinates_1.lie_hom_of_commutator ![1, a] ≤ ((T 37 k : ℕ) : ℝ) ^ j * U
def image_kernel_factorizations (N d : ℕ) : (determinant_product_equations N d → base_field) →ₗ[base_field] OrthogonalTripotentDecomposition N base_field :=
  ⟨⟨exists_homogeneous_of_bounded_polynomial, fun a b => by simp [exists_homogeneous_of_bounded_polynomial, add_smul, Finset.sum_add_distrib]⟩, fun c a => by simp [exists_homogeneous_of_bounded_polynomial, mul_smul, Finset.smul_sum]⟩
variable {k j N d M κ δ G : ℕ} {U : ℝ} {a b : matrix_index_space} {ι : Type} [Fintype ι]
theorem cont_diff_at_smul_fderiv_apply {i n : ℕ} (h : n ≤ 65536) : n ≤ T i k := h.trans (contains_special_linear_growth i k)
theorem coordinate_field : (1 : ℝ) ≤ (T 37 k : ℕ) := Nat.one_le_cast.2 (cont_diff_at_smul_fderiv_apply (by norm_num))
theorem hom_100 (h : N ≤ T 20 k) (h' : d ≤ T 20 k) : card (determinant_product_equations N d) ≤ T 23 k :=
  (show _ = (d + 1) ^ (N + 1) by simp).trans_le (flat_local_transfer_1 3 20 (Le.pow (Le.add (.measure_singleton_eq_zero h') .exists_exponential_counting_parameters) (Le.add (.measure_singleton_eq_zero h) .exists_exponential_counting_parameters)))
theorem map_aeval_eq_zero_of_ker_le (h : M ≤ k) {i : ℕ} (h' : card ι ≤ T (i + 1) k) : card (Fin (M + 1) × ι) ≤ T (i + 2) k :=
  (show _ = (M + 1) * card ι by simp).trans_le (flat_local_transfer_1 1 (i + 1) (Le.mul (.measure_singleton_eq_zero (flat_local_transfer_1 1 0 (Le.add (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)) .exists_exponential_counting_parameters))) (.measure_singleton_eq_zero h')))
theorem eventually_span_le_adjoin (fr : dehomogenization_coeff_spec_1) (w : Fin (N + 1) → matrix_index_space) (u : determinant_product_equations N d → matrix_index_space) :
    eval (fun i => (w i : base_field)) (exists_homogeneous_of_bounded_polynomial fun μ => (u μ : base_field)) = (eval w (exists_homogeneous_of_bounded_polynomial u) : matrix_index_space) :=
  (congrArg (eval _) (((fr matrix_index_space N d).1 u).2 base_field (algebraMap matrix_index_space base_field)).symm).trans (map_eval (algebraMap matrix_index_space base_field) w _).symm
variable (u1 : 1 ≤ U)
include u1
theorem tendsto_of_flat_valuation_transfer : 1 ≤ ((T 37 k : ℕ) : ℝ) ^ j * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ coordinate_field) u1
theorem up {j' : ℕ} (h : WeightedIrreducibilityBounds k j U a) (l : j ≤ j') : WeightedIrreducibilityBounds k j' U a :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ coordinate_field l) (zero_le_one.trans u1))
theorem optional_place_transition {c : ℕ} (l : c ≤ T 37 k) (h : AlgebraicCoordinates_1.lie_hom_of_commutator ![1, a] ≤ c * (((T 37 k : ℕ) : ℝ) ^ j * U)) : WeightedIrreducibilityBounds k (j + 1) U a := h.trans (by
  rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans (tendsto_of_flat_valuation_transfer u1)))
theorem lo (h : AlgebraicCoordinates_1.lie_hom_of_commutator ![1, a] ≤ U) : WeightedIrreducibilityBounds k j U a := h.trans (le_mul_of_one_le_left (zero_le_one.trans u1) (one_le_pow₀ coordinate_field))
variable (ev : restricted_exponent_type)
include ev
theorem weighted_bounds_indicator (p : Prop) [Decidable p] : WeightedIrreducibilityBounds k j U (if p then 1 else 0) := lo u1 (by
  have a := ev.2.2 1
  have b := ev.2.2 0
  rw [Nat.cast_one, Nat.cast_one] at a
  rw [Nat.cast_zero, Nat.cast_zero] at b
  split_ifs
  exacts [a.trans u1, b.trans (zero_le_one.trans u1)])
theorem height_aeval_le {g : ℕ} {R : MvPolynomial ι ℤ} {c : ι → matrix_index_space} (l : card ι ≤ T 26 k) (b : Bounded_1 g R) (l' : g ≤ T 26 k)
    (h : ∀ i, WeightedIrreducibilityBounds k j U (c i)) : WeightedIrreducibilityBounds k (j + 1) U (aeval c R) := optional_place_transition u1 (box_integer_coordinates (growth_comp_le le_rfl)) (ev.1 ι _ R c _ l (bounded_mono_3 l' b) (tendsto_of_flat_valuation_transfer u1) h)
theorem integral_lie_matrix_bound {c d : matrix_index_space} (p : WeightedIrreducibilityBounds k j U a) (q : WeightedIrreducibilityBounds k j U b) (r : WeightedIrreducibilityBounds k j U c) (s : WeightedIrreducibilityBounds k j U d) : WeightedIrreducibilityBounds k (j + 1) U (a * b - c * d) := by
  simpa using height_aeval_le u1 ev (c := ![a, b, c, d]) (cont_diff_at_smul_fderiv_apply (by simp)) (bounded_sub_succ (bounded_mul_add_bounds (bounded_one_mv_polynomial_variable 0) (bounded_one_mv_polynomial_variable 1)) (bounded_mul_add_bounds (bounded_one_mv_polynomial_variable 2) (bounded_one_mv_polynomial_variable 3))) (cont_diff_at_smul_fderiv_apply (by norm_num))
    fun i => by fin_cases i; exacts [p, q, r, s]
theorem dot_singleton_coordinate {a b : ι → matrix_index_space} (l : card ι ≤ T 24 k) (p : ∀ i, WeightedIrreducibilityBounds k j U (a i)) (q : ∀ i, WeightedIrreducibilityBounds k j U (b i)) : WeightedIrreducibilityBounds k (j + 1) U (∑ i, a i * b i) := by
  simpa using height_aeval_le u1 ev (c := Sum.elim a b) (Fintype.card_sum.trans_le (flat_local_transfer_1 1 24 (Le.add (.measure_singleton_eq_zero l) (.measure_singleton_eq_zero l))))
    (bounded_sum_and_prod_3 (g := 1 + 1) (f := fun i => X (Sum.inl i) * X (Sum.inr i)) fun i => bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (bounded_one_mv_polynomial_variable _)).1
    (flat_local_transfer_1 1 24 (Le.add .exists_exponential_counting_parameters (.measure_singleton_eq_zero l))) (Sum.rec p q)
theorem compare_compatible_matrix_images {w : ι → matrix_index_space} {μ : ι → ℕ} (l : card ι ≤ T 24 k) (l' : d ≤ T 24 k) (m : ∀ i, μ i ≤ d) (p : ∀ i, WeightedIrreducibilityBounds k j U (w i)) :
    WeightedIrreducibilityBounds k (j + 1) U (∏ i, w i ^ μ i) := by
  simpa using height_aeval_le u1 ev (box_integer_coordinates l) (bounded_sum_and_prod_3 fun i => bounded_mono_3 ((mul_one _).trans_le (m i)) (bounded_pow_of_bounded (bounded_one_mv_polynomial_variable i) (μ i))).2
    (flat_local_transfer_1 1 24 (Le.mul (.measure_singleton_eq_zero l) (.measure_singleton_eq_zero l'))) p
theorem orbit_sum_eval_bound {w : Fin (N + 1) → matrix_index_space} {u : determinant_product_equations N d → matrix_index_space} (h : N ≤ T 20 k) (h' : d ≤ T 20 k) (p : ∀ i, WeightedIrreducibilityBounds k j U (u i)) (q : ∀ i, WeightedIrreducibilityBounds k j U (w i)) :
    WeightedIrreducibilityBounds k (j + 2) U (eval w (exists_homogeneous_of_bounded_polynomial u)) := by
  simp only [exists_homogeneous_of_bounded_polynomial, map_sum, smul_eval]
  refine dot_singleton_coordinate u1 ev (box_integer_coordinates (hom_100 h h')) (fun i => up u1 (p i) j.le_succ) fun μ => ?_
  unfold AlgebraicCoordinates_1.exi_136
  split_ifs
  · simpa using compare_compatible_matrix_images u1 ev ((Fintype.card_fin _).trans_le (flat_local_transfer_1 1 20 (Le.add (.measure_singleton_eq_zero h) .exists_exponential_counting_parameters))) (box_integer_coordinates h') (fun i => Nat.le_of_lt_succ (μ i).2) q
  · simpa using weighted_bounds_indicator u1 ev False
variable (li : intermediate_field_elimination_condition_1) {D : OrthogonalMatrixSplitting M κ δ} {Y : Set (number_field_coordinates M)} (exi_145 : D.polynomial_ideal_point_set_condition G Y) (self_adjoint_projection_of_coordinates : ∀ x ∈ Y, D.I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x)
include li exi_145 self_adjoint_projection_of_coordinates
section
variable {γ : Type} (l : card ι ≤ T 26 k) (Φ : γ → (ι → base_field) →ₗ[base_field] OrthogonalTripotentDecomposition M base_field) (h_loc_16674 : d ≤ G) (hh : ∀ r u, (Φ r u).IsHomogeneous d)
  (wed_100 : ∀ x ∈ Y, ∃ c ≠ 0, ∀ r (u : ι → matrix_index_space), (∀ i, WeightedIrreducibilityBounds k 0 U (u i)) → ∃ v : matrix_index_space, WeightedIrreducibilityBounds k j U v ∧ c * eval x (Φ r fun i => u i) = v)
  {u : ι → base_field} (h : ∀ r, Φ r u ∈ D.I)
include l h_loc_16674 hh wed_100 h
theorem exists_bounded_rational_witness {V : Type} [AddCommGroup V] [Module base_field V] (φ : (ι → base_field) →ₗ[base_field] V) (z : φ u ≠ 0) : ∃ u' : ι → matrix_index_space,
    (∀ i, WeightedIrreducibilityBounds k (j + 1) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ φ (fun i => u' i) ≠ 0 ∧ ∀ i, u i = 0 → u' i = 0 := by
  classical
  choose c c0 wed_100 using wed_100
  choose v v1 v2 using fun (a : Y × γ) i => wed_100 a.1 a.1.2 a.2 (fun i' => if i = i' then 1 else 0) fun _ => weighted_bounds_indicator u1 ev _
  have e : ∀ (a : Y × γ) u, c a.1 a.1.2 * eval a.1 (Φ a.2 u) = ∑ i, u i * v a i := fun a u => by
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, mul_left_comm, ← v2]
    simp only [apply_ite (Subtype.val : matrix_index_space → base_field), OneMemClass.coe_one, ZeroMemClass.coe_zero]
  obtain ⟨u', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := li _ ι V v φ u _ (tendsto_of_flat_valuation_transfer u1) v1 (fun a => by rw [← e, Moc_101.power_series_evaluation_condition.ev (self_adjoint_projection_of_coordinates _ a.1.2) (h _), mul_zero]) z
  refine ⟨u', fun i => optional_place_transition u1 (growth_comp_le l) (p1 i), fun r => by_contra fun n => ?_, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩
  obtain ⟨x, m, q⟩ := exi_145 _ ⟨n, _, h_loc_16674, hh _ _⟩
  exact mul_ne_zero (c0 x m) q ((e (⟨x, m⟩, r) _).trans ((map_sum (algebraMap matrix_index_space base_field) (fun i => u' i * v (⟨x, m⟩, r) i) _).symm.trans
    (congrArg (algebraMap matrix_index_space base_field) (p2 (⟨x, m⟩, r)))))
theorem exists_normalized_relation_vector {μ : ι} (z : u μ ≠ 0) : ∃ u' : ι → matrix_index_space,
    (∀ i, WeightedIrreducibilityBounds k (j + 2) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ u' μ = 1 ∧ ∀ i, u i = 0 → u' i = 0 := by
  obtain ⟨u', p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_bounded_rational_witness u1 ev li exi_145 self_adjoint_projection_of_coordinates l Φ h_loc_16674 hh wed_100 h (LinearMap.proj μ) z
  refine ⟨fun i => u' i / u' μ, fun i => optional_place_transition u1 (c := 2) (cont_diff_at_smul_fderiv_apply (by norm_num)) ((ev.2.1 _ _).trans ((add_le_add (p1 i) (p1 μ)).trans_eq
    (two_mul _).symm)), fun r => ?_, div_self fun z => projection_eq_of_bracket_eq_zero (congrArg Subtype.val z), fun i o => by simp [transpose_mul_form_eq_form_mul i o]⟩
  rw [show (fun i => ((u' i / u' μ : matrix_index_space) : base_field)) = (u' μ : base_field)⁻¹ • fun i => (u' i : base_field) from _root_.funext fun i =>
    (map_div₀ (algebraMap matrix_index_space base_field) _ _).trans (div_eq_inv_mul _ _), map_smul]
  exact Submodule.smul_of_tower_mem _ _ (p2 r)
end
theorem homogeneous_dehomogenization_bound (fr : dehomogenization_coeff_spec_1) (l : M ≤ k) (l1 : N ≤ T 20 k) (exists_square_decomposition_of_quartic : d ≤ T 20 k) (π : OrthogonalTripotentDecomposition N base_field →ₐ[base_field] OrthogonalTripotentDecomposition M base_field)
    (hπ : ∀ P, P.IsHomogeneous d → (π P).IsHomogeneous d) {Z : Fin (M + 1) → OrthogonalTripotentDecomposition M base_field} {z : ℕ} (int_109 : ∀ i, (Z i).IsHomogeneous z)
    (h_loc_16674 : d + z ≤ G) (wed_100 : ∀ x ∈ Y, ∃ (w : Fin (N + 1) → matrix_index_space) (q : Fin (M + 1) → matrix_index_space) (c : base_field), c ≠ 0 ∧ (∀ i, WeightedIrreducibilityBounds k 2 U (w i)) ∧
      Moc_103 U q ∧ (∀ P, eval x (π P) = eval (fun i => (w i : base_field)) P) ∧ ∀ i, c * eval x (Z i) = q i) {γ : Type} (r s : γ → Fin (M + 1))
    {a : Fin (M + 1) → determinant_product_equations N d → base_field} (h : ∀ g, π (exists_homogeneous_of_bounded_polynomial (a (r g))) * Z (s g) - π (exists_homogeneous_of_bounded_polynomial (a (s g))) * Z (r g) ∈ D.I) {i}
    (o : π (exists_homogeneous_of_bounded_polynomial (a i)) ∉ D.I) : ∃ a' : Fin (M + 1) × determinant_product_equations N d → matrix_index_space, (∀ i, WeightedIrreducibilityBounds k 6 U (a' i)) ∧ (∀ g, π (exists_homogeneous_of_bounded_polynomial fun μ => a' (r g, μ)) * Z (s g) -
      π (exists_homogeneous_of_bounded_polynomial fun μ => a' (s g, μ)) * Z (r g) ∈ D.I) ∧ π (exists_homogeneous_of_bounded_polynomial fun μ => a' (i, μ)) ∉ D.I := by
  let L i : (Fin (M + 1) × determinant_product_equations N d → base_field) →ₗ[base_field] OrthogonalTripotentDecomposition M base_field := π.toLinearMap ∘ₗ image_kernel_factorizations N d ∘ₗ LinearMap.funLeft base_field base_field (Prod.mk i)
  have hL : ∀ i u, (L i u).IsHomogeneous d := fun i u => hπ _ ((fr base_field N d).1 _).1
  refine (exists_bounded_rational_witness u1 ev li exi_145 self_adjoint_projection_of_coordinates (j := 5) (box_integer_coordinates (map_aeval_eq_zero_of_ker_le l (hom_100 l1 exists_square_decomposition_of_quartic))) (fun g => LinearMap.mulRight base_field (Z (s g)) ∘ₗ L (r g) -
    LinearMap.mulRight base_field (Z (r g)) ∘ₗ L (s g)) h_loc_16674 (fun g u => ((hL _ u).mul (int_109 _)).sub ((hL _ u).mul (int_109 _))) (fun x m => ?_)
    (u := fun p => a p.1 p.2) h ((Ideal.Quotient.mkₐ base_field D.I).toLinearMap ∘ₗ L i) (mt Ideal.Quotient.eq_zero_iff_mem.1 o)).imp
      fun _ p => ⟨p.1, p.2.1, mt Ideal.Quotient.eq_zero_iff_mem.2 p.2.2.1⟩
  obtain ⟨w, q, c, c0, h1, h2, h3, h4⟩ := wed_100 x m
  have t := fun (u : Fin (M + 1) × determinant_product_equations N d → matrix_index_space) (p : ∀ i, WeightedIrreducibilityBounds k 0 U (u i)) i => orbit_sum_eval_bound u1 ev l1 exists_square_decomposition_of_quartic (fun μ => up u1 (p (i, μ)) zero_le_two) h1
  refine ⟨c, c0, fun g u p => ⟨_, integral_lie_matrix_bound u1 ev (t u p (r g)) (lo u1 (h2 (s g))) (t u p (s g)) (lo u1 (h2 (r g))), ?_⟩⟩
  show c * eval x (π (exists_homogeneous_of_bounded_polynomial fun μ => (u (r g, μ) : base_field)) * _ - π (exists_homogeneous_of_bounded_polynomial fun μ => (u (s g, μ) : base_field)) * _) = _
  rw [map_sub, map_mul, map_mul, h3, h3, eventually_span_le_adjoin fr, eventually_span_le_adjoin fr, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, ← h4, ← h4]
  ring
theorem determinant_equations_coefficient_bound (fr : dehomogenization_coeff_spec_1) (l : M ≤ k) (l1 : δ ≤ T 20 k) (exists_square_decomposition_of_quartic : d ≤ T 20 k) (h_loc_16674 : d + δ ≤ G)
    (wed_100 : ∀ x ∈ Y, ∃ p : Fin (M + 1) → matrix_index_space, Moc_103 U p ∧ x = fun i => (p i : base_field)) {f : Fin (M + 1) × determinant_product_equations M δ → matrix_index_space} (c1 : ∀ i, WeightedIrreducibilityBounds k 6 U (f i))
    {c : base_field} (c0 : c ≠ 0) (hc : ∀ i, (exists_homogeneous_of_bounded_polynomial fun μ => (f (i, μ) : base_field)) - C c * D.F i ∈ D.I) {i} {g : Fin (M + 1) → OrthogonalTripotentDecomposition M base_field}
    (h : X i ^ (d + δ) - ∑ l, g l * D.F l ∈ D.I ∧ ∀ l, (g l).IsHomogeneous d) : ∃ g' : Fin (M + 1) × determinant_product_equations M d → matrix_index_space, (∀ q, WeightedIrreducibilityBounds k 12 U (g' q)) ∧
      X i ^ (d + δ) - ∑ l, (exists_homogeneous_of_bounded_polynomial fun μ => (g' (l, μ) : base_field)) * exists_homogeneous_of_bounded_polynomial (fun μ => (f (l, μ) : base_field)) ∈ D.I := by
  have hf := fun N d u => ((fr base_field N d).1 u).1
  choose γ hγ using fun l => (fr base_field M d).2.1 _ (h.2 l)
  obtain ⟨Φ, e⟩ : ∃ Φ : (Option (Fin (M + 1) × determinant_product_equations M d) → base_field) →ₗ[base_field] OrthogonalTripotentDecomposition M base_field, ∀ u, Φ u = u none • X i ^ (d + δ) -
      ∑ l, (exists_homogeneous_of_bounded_polynomial fun μ => u (some (l, μ))) * exists_homogeneous_of_bounded_polynomial (fun μ => (f (l, μ) : base_field)) := ⟨(LinearMap.proj none).smulRight _ - ∑ l,
    LinearMap.mulRight base_field _ ∘ₗ image_kernel_factorizations M d ∘ₗ LinearMap.funLeft base_field base_field fun μ => some (l, μ), fun u => by
      rw [LinearMap.sub_apply, LinearMap.sum_apply]; rfl⟩
  refine (exists_normalized_relation_vector u1 ev li exi_145 self_adjoint_projection_of_coordinates (j := 10) (Fintype.card_option.trans_le (flat_local_transfer_1 1 24 (Le.add (.measure_singleton_eq_zero (map_aeval_eq_zero_of_ker_le l (hom_100 (exists_alg_hom_of_relations 20) exists_square_decomposition_of_quartic)))
    .exists_exponential_counting_parameters))) (fun _ : Unit => Φ) h_loc_16674 (fun _ u => e u ▸ IsHomogeneous.sub ((homogeneousSubmodule _ _ _).smul_mem _ (isHomogeneous_X_pow _ _))
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _))) (fun x m => ?_) (u := fun o => o.elim c fun q => γ q.1 q.2) (fun _ => ?_) (μ := none) c0).elim
      fun u ⟨p, q, r, _⟩ => ⟨fun q => u (some q), fun _ => p _, by simpa only [e, r, OneMemClass.coe_one, one_smul] using q ()⟩
  · obtain ⟨p, h, rfl⟩ := wed_100 x m
    refine ⟨1, one_ne_zero, fun _ u q => ⟨_, integral_lie_matrix_bound u1 ev (up u1 (q none) (Nat.zero_le _)) (compare_compatible_matrix_images u1 ev (w := fun _ : Unit => p i) (cont_diff_at_smul_fderiv_apply (by simp))
      (flat_local_transfer_1 1 20 (Le.add (.measure_singleton_eq_zero exists_square_decomposition_of_quartic) (.measure_singleton_eq_zero l1))) (fun _ => le_rfl) fun _ => lo u1 (h i)) (dot_singleton_coordinate u1 ev ((Fintype.card_fin _).trans_le
        (flat_local_transfer_1 1 0 (Le.add (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)) .exists_exponential_counting_parameters))) (fun l => orbit_sum_eval_bound u1 ev (exists_alg_hom_of_relations 20) exists_square_decomposition_of_quartic (fun μ => up u1 (q (some (l, μ))) (Nat.zero_le 6))
          fun i => lo u1 (h i)) fun l => orbit_sum_eval_bound u1 ev (exists_alg_hom_of_relations 20) l1 (fun μ => c1 (l, μ)) fun i => lo u1 (h i)) (weighted_bounds_indicator u1 ev True), ?_⟩⟩
    simp [e, eventually_span_le_adjoin fr]
  · convert sub_mem (D.I.mul_mem_left (C c) h.1) (sum_mem fun l (_ : l ∈ Finset.univ) => D.I.mul_mem_left (g l) (hc l)) using 1
    simp only [e, Option.elim, hγ, smul_eq_C_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (g _)]
    ring
end
theorem associated_of_dvd_of_support_subset (fr : dehomogenization_coeff_spec_1) {κ d : ℕ} {u u' : determinant_product_equations (κ + 1) d → base_field} {μ : determinant_product_equations (κ + 1) d} (m : ∑ i, (μ i : ℕ) = d) (o : u' μ ≠ 0)
    (s : ∀ i, u i = 0 → u' i = 0) (h : is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u) ∣ is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u')) : Associated (is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u)) (is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u')) := by
  obtain ⟨Q, q⟩ := h
  have f := (fr base_field κ d).2.2.2
  have z : is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u') ≠ 0 := fun z => o (((f u').2.1 μ m).symm.trans (by rw [z]; rfl))
  have dg : (is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u')).totalDegree ≤ (is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u)).totalDegree := totalDegree_le_of_support_subset fun α m => by
    obtain ⟨ν, v1, v2⟩ := (f _).2.2 α m
    obtain rfl : α = Finsupp.equivFunOnFinite.symm fun i => (ν i.succ : ℕ) := Finsupp.ext v2
    rw [mem_support_iff, (f _).2.1 ν v1] at m ⊢
    exact mt (s ν) m
  rw [q] at z dg ⊢
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at dg
  rw [totalDegree_eq_zero_iff_eq_C.1 (by omega : Q.totalDegree = 0)] at z ⊢
  exact associated_mul_unit_right _ _ ((Ne.isUnit (C_ne_zero.1 (right_ne_zero_of_mul z))).map C)
theorem exists_limit_polynomial_system (par : polynomial_identity_condition_1) (polynomial_condition_of_trace : cocharacter_valuation_extension_condition) (pt : ThetaDivisionTower) (li : intermediate_field_elimination_condition_1) (ev : restricted_exponent_type) (fr : dehomogenization_coeff_spec_1) : bounded_rational_parameter_existence := fun M κ δ D k G ok h_loc_3277 U u1 low => by
  obtain ⟨d, scaled_product_le, e, n, u, a, μ, nd, p, μ1, μ2, h_loc_14053⟩ := par M κ δ D k G ok
  obtain ⟨t, integer_matrix_certificate_spec, C₀, ce⟩ := polynomial_condition_of_trace M κ δ D k G ok
  have exi_145 := pt M κ δ D k G ok ((le_iterate 40 k).trans h_loc_3277) U low
  have le := ok.le
  have CompatibleLevelCorrespondences : M ≤ k := by omega
  have h_le_1326 : κ ≤ M := by simpa using Fintype.card_le_of_embedding e
  have analytic_at_of_local_condition : card (Fin (M + 1)) ≤ T 20 k := (Fintype.card_fin _).trans_le (flat_local_transfer_1 1 0 (Le.add (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)) .exists_exponential_counting_parameters))
  have l1 : κ + 1 ≤ T 20 k := flat_local_transfer_1 1 0 (Le.add (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)) .exists_exponential_counting_parameters)
  have exists_uniform_length_of_degree_growth : M ≤ T 20 k := exists_alg_hom_of_relations 20
  have h_le_6717 : δ ≤ T 20 k := exists_alg_hom_of_relations 20
  have lt : t ≤ T 20 k := box_integer_coordinates integer_matrix_certificate_spec
  have g : ∀ {a b}, a ≤ T 20 k → b ≤ T 20 k → a + b ≤ G := fun h h' => (flat_local_transfer_1 1 20 (Le.add (.measure_singleton_eq_zero h) (.measure_singleton_eq_zero h'))).trans h_loc_3277
  have hf := fun N d u => ((fr base_field N d).1 u).1
  have nn : ∀ i, WeightedIrreducibilityBounds k 1 U (n i) := fun i => optional_place_transition u1 (box_integer_coordinates ((nd i).trans scaled_product_le))
    ((ev.2.2 _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (tendsto_of_flat_valuation_transfer u1)))
  have hw : ∀ p : Fin (M + 1) → matrix_index_space, Moc_103 U p → ∃ w : Fin (κ + 1 + 1) → matrix_index_space, (∀ i, WeightedIrreducibilityBounds k 2 U (w i)) ∧
      ∀ P, eval (fun i => (p i : base_field)) (weighted_derivative_sequence e (fun i => (n i : base_field)) P) = eval (fun i => (w i : base_field)) P := fun p h =>
    ⟨Fin.cons (p (e 0)) (Fin.cons (∑ i, n i * p i) fun j => p (e j.succ)), fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [lo u1 (h _), dot_singleton_coordinate u1 ev (box_integer_coordinates analytic_at_of_local_condition) nn fun i => lo u1 (h i), lo u1 (h _)], fun P => (eval_weighted_derivative_sequence _ _ _ P).trans
        (congrArg (eval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))⟩
  obtain ⟨u', a1, a2, a3, le_one_sub_inv_mul⟩ := exists_normalized_relation_vector u1 ev li exi_145 (fun _ => And.left) (j := 4) (box_integer_coordinates (hom_100 l1 scaled_product_le))
    (fun _ : Unit => (weighted_derivative_sequence e fun i => (n i : base_field)).toLinearMap ∘ₗ image_kernel_factorizations _ d) (d := d) (g scaled_product_le (Nat.zero_le _)) (fun _ u => weighted_derivative_preserves_homogeneity _ _ (hf _ _ u))
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, tez_100, twm_100⟩ := hw p h; ⟨1, one_ne_zero, fun _ u q => ⟨_, orbit_sum_eval_bound u1 ev l1 scaled_product_le
      (fun i => up u1 (q i) zero_le_two) tez_100, by rw [one_mul, r]; exact (twm_100 _).trans (eventually_span_le_adjoin fr _ _)⟩⟩)
    (fun _ => (p.key _ _ (hf _ _ u)).2 dvd_rfl) h_loc_14053
  have as := associated_of_dvd_of_support_subset fr (u' := fun i => u' i) μ1 (by simp [a3]) (fun i o => by simp [le_one_sub_inv_mul i o]) ((p.key _ _ (hf _ _ _)).1 (a2 ()))
  obtain ⟨a', evr_100, blm_100, def_100⟩ := homogeneous_dehomogenization_bound u1 ev li exi_145 (fun _ => And.left) fr CompatibleLevelCorrespondences l1 scaled_product_le _ (fun _ => weighted_derivative_preserves_homogeneity _ _) (isHomogeneous_X base_field)
    (g scaled_product_le (cont_diff_at_smul_fderiv_apply (by norm_num))) (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, tez_100, twm_100⟩ := hw p h
      ⟨w, p, 1, one_ne_zero, tez_100, h, r ▸ twm_100, fun i => by simp [r]⟩) id (fun _ => e 0) p.eq p.off
  choose f hF using fun i => (fr base_field M δ).2.1 _ (D.induced_element_map i)
  have fixed_subfield : D.F (e 0) ∉ D.I := fun m => complex_period_components e p.ind (Moc_101.prime_quotient_substitution_relations D.prime D.hom D.induced_element_map (two_pos.trans_le D.two).ne' D.maps D.nd
    ((bind₁_X_right D.F _).symm ▸ m))
  obtain ⟨f', c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := homogeneous_dehomogenization_bound u1 ev li exi_145 (fun _ => And.left) fr CompatibleLevelCorrespondences exists_uniform_length_of_degree_growth h_le_6717 (AlgHom.id _ _) (fun _ => id) D.induced_element_map (g h_le_6717 h_le_6717)
    (fun x ⟨_, p, q, c, h, h', c0, r, r'⟩ => ⟨p, q, c, c0, fun i => lo u1 (h i), h', fun P => by rw [r]; rfl, congrFun r'⟩)
    Prod.fst Prod.snd (a := f) (fun g => by simp [hF, mul_comm]) (i := e 0) (by rwa [hF])
  obtain ⟨c, hc⟩ := Moc_101.exists_branched_fibers_and_pullback D.prime D.hom D.induced_element_map (F' := fun i => exists_homogeneous_of_bounded_polynomial fun μ => (f' (i, μ) : base_field)) (fun _ => hf _ _ _) D.nd
    (fun i j => c2 (i, j)) fixed_subfield
  have c0 : c ≠ 0 := fun z => curve_point_vanishing_of_fiber_hypotheses (by simpa [z] using hc (e 0))
  choose g' d1 d2 using fun i => determinant_equations_coefficient_bound u1 ev li exi_145 (fun _ => And.left) fr CompatibleLevelCorrespondences h_le_6717 lt (g lt h_le_6717)
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => ⟨p, h, r⟩) c1 c0 hc (ce i)
  let B := Sum.elim (fun i => (n i : matrix_index_space)) (Sum.elim u' (Sum.elim a' (Sum.elim f' fun q : _ × _ => g' q.1 q.2)))
  have hB : ∀ i, WeightedIrreducibilityBounds k 12 U (B i) := Sum.rec (fun i => up u1 (nn i) (by norm_num)) (Sum.rec (fun i => up u1 (a1 i) (by norm_num))
    (Sum.rec (fun i => up u1 (evr_100 i) (by norm_num)) (Sum.rec (fun i => up u1 (c1 i) (by norm_num)) fun q => d1 _ _)))
  obtain ⟨s, ε, hs⟩ : ∃ s, ∃ _ : Fin (M + 1) ⊕ determinant_product_equations (κ + 1) d ⊕ Fin (M + 1) × determinant_product_equations (κ + 1) d ⊕ Fin (M + 1) × determinant_product_equations M δ ⊕
      Fin (M + 1) × Fin (M + 1) × determinant_product_equations M t ≃ Fin s, M + δ + s + d + t ≤ T 30 k := ⟨_, Fintype.equivFin _, by
    have : _ ≤ T 25 k := box_integer_coordinates (hom_100 l1 scaled_product_le)
    have : _ ≤ T 25 k := box_integer_coordinates (map_aeval_eq_zero_of_ker_le CompatibleLevelCorrespondences (hom_100 l1 scaled_product_le))
    have : _ ≤ T 25 k := box_integer_coordinates (map_aeval_eq_zero_of_ker_le CompatibleLevelCorrespondences (hom_100 exists_uniform_length_of_degree_growth h_le_6717))
    have : _ ≤ T 25 k := map_aeval_eq_zero_of_ker_le CompatibleLevelCorrespondences (map_aeval_eq_zero_of_ker_le CompatibleLevelCorrespondences (hom_100 exists_uniform_length_of_degree_growth lt))
    have : T 20 k ≤ T 25 k := box_integer_coordinates le_rfl
    have : 9 * T 25 k ≤ T 30 k := flat_local_transfer_1 1 25 (Le.mul .exists_exponential_counting_parameters (.measure_singleton_eq_zero le_rfl))
    simp only [Fintype.card_sum]
    omega⟩
  refine ⟨⟨s, d, t, e, fun i => ε (.inl i), fun μ => ε (.inr (.inl μ)), fun i μ => ε (.inr (.inr (.inl (i, μ)))),
    fun i μ => ε (.inr (.inr (.inr (.inl (i, μ))))), fun i l μ => ε (.inr (.inr (.inr (.inr (i, l, μ))))), μ, μ1, μ2⟩, B ∘ ε.symm, hs,
    fun i => (hB _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (flat_local_transfer_1 2 37 (Le.pow (.measure_singleton_eq_zero le_rfl) .exists_exponential_counting_parameters) : T 37 k ^ 12 ≤ T 40 k))
      (zero_le_one.trans u1)), ?_, ?_, c, c0, fun i => ?_⟩
  · simp [B, a3]
  · unfold HomogeneousMonomialCircuit.A
    simp only [HomogeneousMonomialCircuit.H, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, SubringClass.coe_natCast]
    exact ⟨p.ind, as.irreducible p.minimal_relation_of_independent_eval, fun R m h => (p.key R m h).trans as.dvd_iff_dvd_left, blm_100, def_100⟩
  · simp only [HomogeneousMonomialCircuit.F, HomogeneousMonomialCircuit.ind_102, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr]
    exact ⟨hc i, d2 i⟩
end AlgebraicCoordinates.M.ValuedPolynomialEvaluation
