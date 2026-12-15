import P.DisjointAverageNormDistBounds_M20993

set_option autoImplicit false
noncomputable section
open Filter Topology Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
open ComplexOperatorData
namespace analytic_section_polynomial_bound
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

theorem completion_apply_coe_1 (y : S →L[ℂ] S₀) (s : S) : y.completion s = (y s : S₀) := by simp
theorem completion_compare_local_sections (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (x : S →L[ℂ] S) (u : Completion S₀) : (compare_local_sections e e' x).completion u = e.completion (x.completion (e'.completion u)) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp [compare_local_sections]
theorem push {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u a : Completion S} (l : TwoPointTestFunction X u a) :
    TwoPointTestFunction X₀ (y'.completion u) (y.completion a) := by
  obtain ⟨s, p, q⟩ := l
  exact ⟨fun j => y' (s j), ((y'.completion.continuous.tendsto _).comp p).congr fun j => completion_apply_coe_1 _ _,
    ((y.completion.continuous.tendsto _).comp q).congr fun j => (completion_apply_coe_1 _ _).trans (congrArg _ (h _))⟩
theorem two_point_test_completion {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} {y y' : S →L[ℂ] S₀} (h : ∀ s, y (X s) = X₀ (y' s)) {u : Completion S} (l : TwoPointTestFunction X u 0) :
    TwoPointTestFunction X₀ (y'.completion u) 0 := map_zero y.completion ▸ push h l
theorem coordinate_eq_zero_of_single_mem_span {X X' : Module.End ℂ S} (ad : SplitLieQuotient X X') {u : Completion S} (l : TwoPointTestFunction X u 0) : tensor_subspace_condition X' u := fun t => by
  obtain ⟨s, p, q⟩ := l
  refine (tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) p) (((tendsto_const_nhds (x := (t : Completion S))).inner (𝕜 := ℂ) q).congr fun j => ?_)).trans
    (inner_zero_right _)
  rw [Completion.inner_coe, Completion.inner_coe, ad.symm]

variable (k : continuous_matrix_condition_1) (st : matrix_continuity_condition) (subgroup_image_eq_orbit : matrix_continuity_condition_4) (scaled_det_eq_of_mem_span : matrix_continuity_condition_1) {P : ComplexOperatorData S} {P₀ : ComplexOperatorData S₀} (p : P.commuting_lefschetz_and_bounded_operators) (p₀ : P₀.commuting_lefschetz_and_bounded_operators)
  {r r₀ : ℕ} {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀} (f : P.IntegralDifferentialBasis b) (f₀ : P₀.IntegralDifferentialBasis b₀)
include st p in
theorem ball_subset_of_local_bounds {u : Completion S} (m : u ∈ P.completion_submodule) : TwoPointTestFunction P.disjoint_average_norm_dist_bounds u 0 := (((st S P p).1 u).1.1 m).imp fun _ a =>
  ⟨a.1, ((Completion.continuous_coe S).tendsto' 0 0 Completion.coe_zero).comp (a.2 _ (by simp))⟩
include k st subgroup_image_eq_orbit scaled_det_eq_of_mem_span p p₀ f f₀
theorem exists_multiple_of_eigenvalue_mem {y y' : S →L[ℂ] S₀} (h : ∀ s, y (P.disjoint_average_norm_dist_bounds s) = P₀.disjoint_average_norm_dist_bounds (y' s)) {u : Completion S} (l : TwoPointTestFunction P.disjoint_average_norm_dist_bounds u 0) : co b₀ (y.completion u) = operator_matrix_linear_map b₀ b y *ᵥ co b u := by
  have ad := (k S P p.1).1.adj
  have m : ∑ i, co b u i • b i ∈ P.completion_submodule := f.2 ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, -, lw⟩ := subgroup_image_eq_orbit S P p (u - ∑ i, co b u i • b i) (((scaled_det_eq_of_mem_span S P p r b f).2.2.2.2.2.2.2.1 _).2.2.1 (funext fun i => by
    rw [co, inner_sub_right, f.1.inner_right_fintype]; exact sub_self _)) (P.disjoint_average_norm_dist_bounds, P.complex_endomorphism) (by simp) fun t => by
    rw [inner_sub_right, coordinate_eq_zero_of_single_mem_span ad l t, coordinate_eq_zero_of_single_mem_span ad (ball_subset_of_local_bounds st p m) t, sub_self]
  obtain ⟨s, -, q⟩ := push h lw
  funext i
  have z := tendsto_nhds_unique ((tendsto_const_nhds (x := b₀ i)).inner (𝕜 := ℂ) q)
    (tendsto_const_nhds.congr fun j => (congrFun (((scaled_det_eq_of_mem_span S₀ P₀ p₀ r₀ b₀ f₀).2.2.2.2.2.2.2.2.2.1 P₀.disjoint_average_norm_dist_bounds (by simp)).1 (s j)) i).symm)
  rw [map_sub, inner_sub_right, Pi.zero_apply, sub_eq_zero, map_sum, inner_sum] at z
  refine z.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

theorem intertwining_operator_comparison {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : ∀ s, e (P.disjoint_average_norm_dist_bounds s) = P₀.disjoint_average_norm_dist_bounds (e s)) (h' : ∀ s, e' (P₀.disjoint_average_norm_dist_bounds s) = P.disjoint_average_norm_dist_bounds (e' s)) {x x' x'' : S →L[ℂ] S}
    (a : ∀ s, x (P.disjoint_average_norm_dist_bounds s) = P.disjoint_average_norm_dist_bounds (x' s)) (a' : ∀ s, x'' (P.disjoint_average_norm_dist_bounds s) = P.disjoint_average_norm_dist_bounds (x s)) : operator_matrix_linear_map b₀ b e * completion_tuple b x * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ (compare_local_sections e e' x) := by
  ext i j
  have l := two_point_test_completion h' (ball_subset_of_local_bounds st p₀ (f₀.2.le (Submodule.subset_span ⟨j, rfl⟩)))
  have := exists_multiple_of_eigenvalue_mem k st subgroup_image_eq_orbit scaled_det_eq_of_mem_span p p₀ f f₀ h (two_point_test_completion a' l)
  rw [exists_multiple_of_eigenvalue_mem k st subgroup_image_eq_orbit scaled_det_eq_of_mem_span p p f f a l, ← completion_compare_local_sections, mulVec_mulVec] at this
  exact (congrFun this i).symm
end analytic_section_polynomial_bound
open analytic_section_polynomial_bound

theorem matrix_norm_continuity : height_data_analytic_differential_condition → continuous_matrix_condition_1 → matrix_continuity_condition → matrix_continuity_condition_4 → matrix_continuity_condition_1 → matrix_family_continuity_condition → operator_matrix_transport_and_adjoint := by
  intro pl k st subgroup_image_eq_orbit scaled_det_eq_of_mem_span tr S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ p p₀ io f f₀ hN
  have n : ∀ s, e (P.N s) = P₀.N (e s) := fun s => by simp [← hN, compare_local_sections, io.left]
  have h : ∀ s, e (P.disjoint_average_norm_dist_bounds s) = P₀.disjoint_average_norm_dist_bounds (e s) := fun s => by simp [ComplexOperatorData.disjoint_average_norm_dist_bounds, ComplexOperatorData.bounded_polynomial_projection, n, io.d]
  have h' : ∀ s, e' (P₀.disjoint_average_norm_dist_bounds s) = P.disjoint_average_norm_dist_bounds (e' s) := fun s => by rw [← io.left (P.disjoint_average_norm_dist_bounds _), h, io.right]
  have w : ∀ s, P.N (P.disjoint_average_norm_dist_bounds s) = P.disjoint_average_norm_dist_bounds (P.N s) - P.disjoint_average_norm_dist_bounds s := fun s => by
    have := LinearMap.congr_fun (k S P p.1).2.2.2.2.2.2.2.2.1 s
    rw [neg_one_smul] at this
    exact (eq_add_of_sub_eq' this).trans (sub_eq_add_neg _ _).symm
  have lie_adjoint_matrix : operator_matrix_linear_map b₀ b e * completion_tuple b P.N * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ P₀.N :=
    hN ▸ intertwining_operator_comparison k st subgroup_image_eq_orbit scaled_det_eq_of_mem_span p p₀ f f₀ h h' (x' := P.N - 1) (x'' := P.N + 1) (fun s => by simp [w]) fun s => by simp [w]
  refine ⟨lie_adjoint_matrix, fun x c => intertwining_operator_comparison k st subgroup_image_eq_orbit scaled_det_eq_of_mem_span p p₀ f f₀ h h' (LinearMap.congr_fun c.eq) (LinearMap.congr_fun c.eq), fun s z => ?_, fun padic_value_prime_zpow => ?_⟩
  · rw [← completion_apply_coe_1]
    exact exists_multiple_of_eigenvalue_mem k st subgroup_image_eq_orbit scaled_det_eq_of_mem_span p p₀ f f₀ h ⟨fun _ => s, tendsto_const_nhds, by simp only [z, Completion.coe_zero]; exact tendsto_const_nhds⟩
  obtain ⟨rfl, -, i, q, -, -, -, t⟩ := tr S P S₀ P₀ e e' r r₀ b b₀ p p₀ io f f₀
  obtain ⟨eL, lambda_eq_neg_smul_inverse⟩ := t padic_value_prime_zpow
  obtain ⟨-, -, -, -, g, s, -⟩ := scaled_det_eq_of_mem_span S P p r b f
  obtain ⟨-, -, -, -, -, s₀, -⟩ := scaled_det_eq_of_mem_span S₀ P₀ p₀ r b₀ f₀
  have eT : completion_tuple b₀ P₀.T * operator_matrix_linear_map b₀ b e = operator_matrix_linear_map b₀ b e * completion_tuple b P.T := by
    simp only [ComplexOperatorData.T, map_add, map_smul, map_sub, ← lie_adjoint_matrix, ← eL, ← lambda_eq_neg_smul_inverse, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, i, mul_one]
  have c := ((pl _ P.n _).1 _ _ eT).2
  have o := ((pl _ P.n _).2.2.1 g).2.2.2.2.1
  rw [← s] at c o
  rw [io.n_eq, ← s₀, ← q, mul_assoc, i, mul_one] at c
  have := congrArg (· * completion_tuple b P.σ) c
  simp only [mul_assoc, o, mul_one] at this
  rw [← this, conjTranspose_conjTranspose]
end ProjectiveVarieties_1.centralizes_rational_vector
