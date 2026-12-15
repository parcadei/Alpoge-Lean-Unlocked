import P.ValuationComparisonOfLinearForms_M66699

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {W : ℤ → Submodule ℝ G}

theorem LocalProjectiveCoordinates.triple_iterate_le_of_ack_bound (C : LocalProjectiveCoordinates κ θ) (x y : G) : κ x y ^ 2 ≤ ApproximateQuadraticForm κ θ x x * ApproximateQuadraticForm κ θ y y := by
  have := C.exists_uniform_bound_of_small_sq_integral x (θ y)
  rwa [C.approximate_quadratic_form_invariant, LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, C.sq, neg_sq] at this

theorem LocalProjectiveCoordinates.quadratic_form_sum_le (C : LocalProjectiveCoordinates κ θ) {ι : Type} {s : Finset ι} {v : ι → G} {A : ℝ} (h : ∀ i ∈ s, ApproximateQuadraticForm κ θ (v i) (v i) ≤ A) :
    ApproximateQuadraticForm κ θ (∑ i ∈ s, v i) (∑ i ∈ s, v i) ≤ s.card ^ 2 * A := by
  rw [LinearMap.map_sum₂]
  refine (Finset.sum_le_card_nsmul _ _ (s.card * A) fun i hi => ?_).trans_eq (by rw [nsmul_eq_mul]; ring)
  rw [map_sum]
  refine (Finset.sum_le_card_nsmul _ _ A fun j hj => ?_).trans_eq (nsmul_eq_mul _ _)
  have := C.dot_mul_vec_nonneg_of_mem (v i - v j)
  simp only [map_sub, LinearMap.sub_apply] at this
  linarith [h i hi, h j hj, C.approximate_quadratic_form_comm (v i) (v j)]

theorem approximate_quadratic_form_smul_diag (c : ℝ) (x : G) : ApproximateQuadraticForm κ θ (c • x) (c • x) = c ^ 2 * ApproximateQuadraticForm κ θ x x := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem LocalProjectiveCoordinates.quadratic_add_rat_smul (C : LocalProjectiveCoordinates κ θ) (x y : G) : ApproximateQuadraticForm κ θ (x + y) (x + y) ≤ 2 * ApproximateQuadraticForm κ θ x x + 2 * ApproximateQuadraticForm κ θ y y := by
  have := C.dot_mul_vec_nonneg_of_mem (x - y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
  linarith

theorem LocalProjectiveCoordinates.quadratic_sub_le (C : LocalProjectiveCoordinates κ θ) (x y : G) : ApproximateQuadraticForm κ θ (x - y) (x - y) ≤ 2 * ApproximateQuadraticForm κ θ x x + 2 * ApproximateQuadraticForm κ θ y y := by
  have := C.dot_mul_vec_nonneg_of_mem (x + y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
  linarith

theorem LocalProjectiveCoordinates.faithful_killing_representation (C : LocalProjectiveCoordinates κ θ) {x : G} (h : ∀ u, κ u x = 0) : x = 0 :=
  C.scalar_eq_zero_of_zero_map (by rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, C.symm, h, neg_zero])

theorem LocalProjectiveCoordinates.ad_annihilates_of_nilpotent_projection (C : LocalProjectiveCoordinates κ θ) {x : G} (h : ∀ u : G, ⁅x, u⁆ = 0) : x = 0 := C.faithful_killing_representation fun u => by
  rw [C.tr, show ad x = 0 from LinearMap.ext h, mul_zero, map_zero]

theorem lift_unique_of_jacobian (C : LocalProjectiveCoordinates κ θ) (F : BoundedLieFiltration W) (D : Dual κ W) {y E E' : G} (a : E ∈ W 1) (a' : E' ∈ W 1)
    (b : y - (E + θ E) ∈ W 0) (b' : y - (E' + θ E') ∈ W 0) : E = E' := by
  have m := sub_mem a a'
  refine sub_eq_zero.1 (C.scalar_eq_zero_of_zero_map (neg_eq_zero.2 ((D 0 _).1 ?_ _ m)))
  rw [neg_zero]
  convert sub_mem (sub_mem b' b) (F.anti zero_le_one m) using 1
  rw [map_sub]
  abel

section
variable [FiniteDimensional ℝ G] (C : LocalProjectiveCoordinates κ θ) (F : BoundedLieFiltration W) (D : Dual κ W) {s : Finset ℤ}
  (hR : ∀ b, ∀ x ∈ transfer_invariant_valuation_predicate W θ b, x ≠ 0 → b ∈ s)
include C F D hR
theorem quadratic_form_orthogonal_sum (x : G) : ∃ v : ℤ → G, ∑ c ∈ s, v c = x ∧ (∀ c, v c ∈ transfer_invariant_valuation_predicate W θ c) ∧
    (∀ c ∈ s, ApproximateQuadraticForm κ θ (v c) x = ApproximateQuadraticForm κ θ (v c) (v c)) ∧ ∀ f : ℤ → ℝ,
      ApproximateQuadraticForm κ θ (∑ c ∈ s, f c • v c) (∑ c ∈ s, f c • v c) = ∑ c ∈ s, f c ^ 2 * ApproximateQuadraticForm κ θ (v c) (v c) := by
  obtain ⟨π, -, h2, h3, -⟩ := exists_bounded_irreducible_cover C F D hR
  have k : ∀ (f : ℤ → ℝ), ∀ c ∈ s, ApproximateQuadraticForm κ θ (π c x) (∑ d ∈ s, f d • π d x) = f c * ApproximateQuadraticForm κ θ (π c x) (π c x) := fun f c m => by
    rw [map_sum, Finset.sum_eq_single_of_mem c m fun d _ n => by
      rw [map_smul, distinct_grades_orthogonal C F D (h3 c x).1 (h3 d x).1 n, smul_zero], map_smul, smul_eq_mul]
  refine ⟨(π · x), h2 x, fun c => (h3 c x).1, fun c m => by
    simpa only [Pi.one_apply, one_smul, h2, one_mul] using k 1 c m, fun f => ?_⟩
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun c m => ?_
  rw [LinearMap.map_smul₂, k f c m, smul_eq_mul]
  ring

theorem quadratic_form_le_of_weight_bound {g : G →ₗ[ℝ] G} {f : ℤ → ℝ} (hg : ∀ b, ∀ x ∈ transfer_invariant_valuation_predicate W θ b, g x = f b • x) {b : ℤ} {x : G} (hx : x ∈ W b) {A : ℝ}
    (hA : ∀ c ∈ s, b ≤ c → f c ^ 2 ≤ A) : ApproximateQuadraticForm κ θ (g x) (g x) ≤ A * ApproximateQuadraticForm κ θ x x := by
  obtain ⟨v, e, m, o, q⟩ := quadratic_form_orthogonal_sum C F D hR x
  have e1 : g x = ∑ c ∈ s, f c • v c := by
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun c _ => hg c _ (m c)
  have e2 := q 1
  simp only [Pi.one_apply, one_smul, e, one_pow, one_mul] at e2
  rw [e1, q, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun c k => ?_
  rcases le_or_gt b c with l | l
  · exact mul_le_mul_of_nonneg_right (hA c k l) (C.dot_mul_vec_nonneg_of_mem _)
  · rw [← o c k, C.approximate_quadratic_form_comm, quadratic_pairing_eq_zero F D (m c) l hx, mul_zero, mul_zero]
end

variable {ι : Type} {bs : Basis ι ℝ G} {a : Option ι → ℤ} {ψ : ℤ → ℝ} {h x : G} {g : ℝ}
theorem basis_not_mem_succ_chart (i : ι) : bs i ∉ OrbitChartFamily bs a (a (some i) + 1) := fun m => by
  have := mem_orbit_chart_family_iff.1 m i (by simp)
  omega

variable (κ θ bs a ψ h g) in
structure PolynomialExpressionBound : Prop where
  C : LocalProjectiveCoordinates κ θ
  F : BoundedLieFiltration (OrbitChartFamily bs a)
  D : Dual κ (OrbitChartFamily bs a)
  p : θ h = -h
  exi_200 : ∀ i, ⁅h, bs i⁆ - ψ (a (some i)) • bs i ∈ OrbitChartFamily bs a (a (some i) + 1)
  z : a none = 0 ∧ ψ 0 = 0 ∧ 0 ≤ g
  field_tower_derivation_property_of_uniformity : ∀ i j, a j < a i → g ≤ ψ (a i) - ψ (a j)

variable [Fintype ι]
theorem ultrametric_theta_torsion_criterion (C : LocalProjectiveCoordinates κ θ) (F : BoundedLieFiltration (OrbitChartFamily bs a)) (D : Dual κ (OrbitChartFamily bs a)) (b : ℤ) :
    ∀ x ∈ transfer_invariant_valuation_predicate (OrbitChartFamily bs a) θ b, x ≠ 0 → b ∈ Finset.univ.image a := fun x m n => by
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using weight_mem_range_of_ne_zero C F D b x m n

namespace PolynomialExpressionBound
variable (S : PolynomialExpressionBound κ θ bs a ψ h g)
include S
omit [Fintype ι] in
theorem mono {i j : Option ι} (l : a j ≤ a i) : ψ (a j) ≤ ψ (a i) :=
  l.eq_or_lt.elim (fun e => e ▸ le_rfl) fun k => by linarith [S.field_tower_derivation_property_of_uniformity i j k, S.z.2.2]

theorem map_aeval_eq_zero_of_ker_le (b : ℤ) : ∀ x ∈ OrbitChartFamily bs a b, ⁅h, x⁆ - ψ b • x ∈ OrbitChartFamily bs a (b + 1) := fun _ m =>
  mem_comap.1 <| orbit_chart_family_le (P := (OrbitChartFamily bs a (b + 1)).comap (ad h - ψ b • LinearMap.id)) (fun i l => by
    show ⁅h, bs i⁆ - ψ b • bs i ∈ OrbitChartFamily bs a (b + 1)
    rcases l.eq_or_lt with rfl | k
    · exact S.exi_200 i
    · convert add_mem (orbit_chart_family_antitone (show b + 1 ≤ _ by omega) (S.exi_200 i))
        (smul_mem _ (ψ (a (some i)) - ψ b) (orbit_chart_family_antitone (show b + 1 ≤ _ by omega) (mem_orbit_chart_family_self i))) using 1
      module) m

theorem iterated_ratio_analytic_criterion (b : ℤ) : matrix_transform_compatible h (OrbitChartFamily bs a b) := fun x m => by
  simpa using add_mem (orbit_chart_family_antitone (le_add_of_nonneg_right zero_le_one) (S.map_aeval_eq_zero_of_ker_le b x m)) (smul_mem _ (ψ b) m)

theorem ac (b : ℤ) : ∀ x ∈ transfer_invariant_valuation_predicate (OrbitChartFamily bs a) θ b, ⁅h, x⁆ = ψ b • x := fun x m => by
  have k := S.map_aeval_eq_zero_of_ker_le b x m.1
  refine sub_eq_zero.1 (S.C.scalar_eq_zero_of_zero_map ?_)
  have e1 := quadratic_pairing_eq_zero S.F S.D m (lt_add_one b) k
  have e2 := quadratic_pairing_eq_zero S.F S.D m (lt_add_one b) (S.iterated_ratio_analytic_criterion _ _ k)
  rw [S.C.adjoint_complexity_bound, S.p, neg_lie, map_neg, neg_neg] at e2
  generalize hz : ⁅h, x⁆ - ψ b • x = z at e1 e2 ⊢
  nth_rw 2 [← hz]
  rw [map_sub, map_smul, e1, e2, smul_zero, sub_zero]

theorem isolate_weight_component {l : ℝ} (e : ⁅h, x⁆ = l • x) (n : x ≠ 0) : ∃ i, l = ψ (a i) ∧ x ∈ OrbitChartFamily bs a (a i) := by
  obtain ⟨i, m, k⟩ := (bs.repr x).support.exists_min_image (fun i => a (some i)) (by simpa using n)
  have w : x ∈ OrbitChartFamily bs a (a (some i)) := mem_orbit_chart_family_iff.2 fun j u => k j (Finsupp.mem_support_iff.2 u)
  refine ⟨some i, by_contra fun u => ?_, w⟩
  have := S.map_aeval_eq_zero_of_ker_le _ x w
  rw [e, ← sub_smul, smul_mem_iff _ (sub_ne_zero.2 u)] at this
  have := mem_orbit_chart_family_iff.1 this i (Finsupp.mem_support_iff.1 m)
  omega

theorem localized_indicator_weight_sub_eq {l : ℝ} (e : ⁅h, x⁆ = l • x) (analytic_at_of_local_condition : 0 < l) : x ∈ OrbitChartFamily bs a 1 ∧ (x ≠ 0 → g ≤ l) := by
  by_cases n : x = 0
  · exact ⟨n ▸ zero_mem _, fun k => absurd n k⟩
  obtain ⟨i, rfl, m⟩ := S.isolate_weight_component e n
  have k : a none < a i := lt_of_not_ge fun k => by
    have := S.mono k
    rw [S.z.1, S.z.2.1] at this
    linarith
  have := S.field_tower_derivation_property_of_uniformity _ _ k
  rw [S.z.1] at this k
  exact ⟨orbit_chart_family_antitone k m, fun _ => by rwa [S.z.2.1, sub_zero] at this⟩

theorem homogeneous_pullback_vanishing (symmetric_shear_conjugation : 0 < g) (e : ⁅h, x⁆ = 0) : x ∈ OrbitChartFamily bs a 0 := by
  by_cases n : x = 0
  · exact n ▸ zero_mem _
  obtain ⟨i, k, m⟩ := S.isolate_weight_component (l := 0) (by rw [e, zero_smul]) n
  refine orbit_chart_family_antitone (le_of_not_gt fun u => ?_) m
  have := S.field_tower_derivation_property_of_uniformity none i (S.z.1 ▸ u)
  rw [S.z.1, S.z.2.1, ← k] at this
  linarith

variable [FiniteDimensional ℝ G]
theorem exists_nonzero_unit_weight_parametrization (i : Option ι) : ∃ j, a j = -a i ∧ ψ (a j) = -ψ (a i) := by
  rcases i with _ | i
  · exact ⟨none, by simp [S.z.1, S.z.2.1]⟩
  obtain ⟨v, m, k⟩ := exists_graded_representative S.C S.F S.D _ _ (mem_orbit_chart_family_self i)
  have n : θ v ≠ 0 := fun z => basis_not_mem_succ_chart i (by rwa [← S.C.sq v, z, map_zero, sub_zero] at k)
  obtain ⟨j, e⟩ := weight_mem_range_of_ne_zero S.C S.F S.D _ _ (involution_mem_neg_weight S.C m) n
  exact ⟨j, e, e ▸ lie_eigenvalue_unique n (S.ac _ _ (involution_mem_neg_weight S.C m)) (S.C.bracket_involution_eigenvector S.p (S.ac _ _ m))⟩

theorem exists_base_coordinates_of_galois_stable_line {t : G →ₗ[ℝ] G} (exists_injective_matrix_extension : Function.Surjective t) (t1 : ∀ x y, t ⁅x, y⁆ = ⁅t x, t y⁆) (t2 : ∀ x, t (θ x) = θ (t x))
    (matrix_submodule_bound_combined : ∀ i j, 0 < a (some i) + a (some j) → κ (bs j) (t (bs i)) = 0) : t h = h := by
  have k : ∀ b, OrbitChartFamily bs a b ≤ (OrbitChartFamily bs a b).comap t := fun b => orbit_chart_family_le fun i l => by
    have := (S.D (-b) (t (bs i))).2 fun u m =>
      orbit_chart_family_le (P := LinearMap.ker (κ.flip (t (bs i)))) (fun j r => matrix_submodule_bound_combined i j (by omega)) m
    rwa [neg_neg] at this
  refine sub_eq_zero.1 (S.C.ad_annihilates_of_nilpotent_projection (exists_injective_matrix_extension.forall.2 (linear_map_eq_of_sup_top (top_valuation_decomposition S.C S.F S.D) (A := ad (t h - h) ∘ₗ t) (B := 0) fun b x m => ?_)))
  show ⁅t h - h, t x⁆ = 0
  rw [sub_lie, ← t1, S.ac b x m, S.ac b (t x) ⟨k _ m.1, mem_comap.2 (t2 x ▸ k _ m.2)⟩, map_smul, sub_self]
end PolynomialExpressionBound

theorem scaled_dual_basis_expansion (C : LocalProjectiveCoordinates κ θ) {d : ι → G} {Δ : ℝ} (exists_continuous_polynomial_divided_difference : ∀ x i, κ x (d i) = Δ * bs.repr x i) (x : G) :
    Δ • x = ∑ i, κ (bs i) x • d i := sub_eq_zero.1 (C.faithful_killing_representation fun u => by
  rw [map_sub, map_sum, map_smul, sub_eq_zero]
  conv_lhs => rw [← bs.sum_repr u, LinearMap.map_sum₂, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, exists_continuous_polynomial_divided_difference, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  ring)

variable [FiniteDimensional ℝ G] {χ : Option ι → ℝ} {u Δ : ℝ} {d : ι → G} (C : LocalProjectiveCoordinates κ θ) (u1 : 1 ≤ u) (pos : ∀ i, 0 < χ i)
  (up : ∀ i j, |ApproximateQuadraticForm κ θ (bs i) (bs j)| ≤ u * χ (some i)) (lo : ∀ x i, χ (some i) * bs.repr x i ^ 2 ≤ u * ApproximateQuadraticForm κ θ x x)
include C u1 pos up lo
theorem weight_comparison_of_integral_lie_basis (h0 : χ none = 1) (a0 : a none = 0) (val : ∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l)
    (map_zeta_ratio_inv_action : ∀ i j k, ∃ m : ℤ, bs.repr ⁅bs i, bs j⁆ k = m) (determinant_product_equations_of_fintype : ∀ i j, ∃ m : ℤ, κ (bs i) (bs j) = m)
    (unit_equation_ratio_height_le : ∀ i k, ∃ m : ℤ, bs.repr (d i) k = m) (exists_continuous_polynomial_divided_difference : ∀ x i, κ x (d i) = Δ * bs.repr x i) (d0 : Δ ≠ 0) (d1 : Δ ^ 2 ≤ u ^ 2) :
    BoundedLieFiltration (OrbitChartFamily bs a) ∧ Dual κ (OrbitChartFamily bs a) := by
  have u0 : 0 < u := by linarith
  have z : ∀ {r : ℝ}, (∃ m : ℤ, r = m) → r ≠ 0 → 1 ≤ r ^ 2 := by
    rintro _ ⟨m, rfl⟩ n
    exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 n)
  have sz : ∀ x k, (∃ m : ℤ, bs.repr x k = m) → bs.repr x k ≠ 0 → χ (some k) ≤ u * ApproximateQuadraticForm κ θ x x := fun x k m n =>
    (le_mul_of_one_le_right (pos _).le (z m n)).trans (lo x k)
  have two : ∀ i j, ApproximateQuadraticForm κ θ (bs i) (bs i) * ApproximateQuadraticForm κ θ (bs j) (bs j) ≤ u ^ 2 * (χ (some i) * χ (some j)) := fun i j =>
    (mul_le_mul (le_of_abs_le (up i i)) (le_of_abs_le (up j j)) (C.dot_mul_vec_nonneg_of_mem _) (mul_pos u0 (pos _)).le).trans_eq (by ring)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {k : ℕ} i j, k ≤ 4 → u ^ k * (χ i * χ j) ≤ u ^ 4 * (χ i * χ j) := fun i j l =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u1 l) (mul_pos (pos _) (pos _)).le
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => |a i|).bddAbove
  replace hB := fun i => abs_le.1 (hB ⟨some i, rfl⟩)
  refine ⟨⟨orbit_chart_family_antitone, ⟨B + 1, le_bot_iff.1 (orbit_chart_family_le fun i h => by have := hB i; omega),
    top_le_iff.1 fun x _ => mem_orbit_chart_family_iff.2 fun i _ => by have := hB i; omega⟩, fun b b' x hx z hz => ?_⟩,
    fun b x => ⟨fun hx u hu => ?_, fun h => ?_⟩⟩
  · refine orbit_chart_family_le (P := (OrbitChartFamily bs a (b + b')).comap (ad x)) (fun j hj => ?_) hz
    show ⁅x, bs j⁆ ∈ OrbitChartFamily bs a (b + b')
    rw [← lie_skew, neg_mem_iff]
    refine orbit_chart_family_le (P := (OrbitChartFamily bs a (b + b')).comap (ad (bs j))) (fun i hi => mem_orbit_chart_family_iff.2 fun k n => ?_) hx
    have := val (some j) (some i) (some k) none (by
      rw [h0, mul_one]
      exact ((sz _ k (map_zeta_ratio_inv_action j i k) n).trans ((mul_le_mul_of_nonneg_left ((C.power_series_lift_of_generators _ _).trans (two j i)) u0.le).trans_eq
        (by ring))).trans (exists_uniform_valuation_bound_of_is_algebraic (k := 3) _ _ (by norm_num)))
    omega
  · refine orbit_chart_family_le (P := LinearMap.ker (κ u)) (fun j hj => ?_) hx
    refine orbit_chart_family_le (P := LinearMap.ker (κ.flip (bs j))) (fun i hi => by_contra fun n : κ (bs i) (bs j) ≠ 0 => ?_) hu
    have := val (some i) (some j) none none (by
      rw [h0, mul_one]
      exact (z (determinant_product_equations_of_fintype i j) n).trans ((C.triple_iterate_le_of_ack_bound _ _).trans ((two i j).trans (exists_uniform_valuation_bound_of_is_algebraic _ _ (by norm_num)))))
    omega
  · rw [← smul_mem_iff _ d0, scaled_dual_basis_expansion C exists_continuous_polynomial_divided_difference]
    refine sum_mem fun i _ => ?_
    by_cases l : b + 1 ≤ a (some i)
    · rw [h _ (orbit_chart_family_antitone l (mem_orbit_chart_family_self i)), zero_smul]
      exact zero_mem _
    refine smul_mem _ _ (mem_orbit_chart_family_iff.2 fun k n => ?_)
    have shifted_commutator_sandwich_eq_zero := sz _ k (unit_equation_ratio_height_le i k) n
    have mul_106 := lo (θ (d i)) i
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ApproximateQuadraticForm κ θ (d i) (d i) = -(Δ * bs.repr (θ (d i)) i) := by rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, C.symm, exists_continuous_polynomial_divided_difference]
    have q0 : 0 < ApproximateQuadraticForm κ θ (d i) (d i) := (mul_pos_iff_of_pos_left u0).1 ((pos _).trans_le shifted_commutator_sandwich_eq_zero)
    rw [C.approximate_quadratic_form_invariant] at mul_106
    have scaled_product_le_scaled_sq : χ (some i) * ApproximateQuadraticForm κ θ (d i) (d i) ≤ u ^ 3 := le_of_mul_le_mul_right (by
      calc _ = Δ ^ 2 * (χ (some i) * bs.repr (θ (d i)) i ^ 2) := by rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection]; ring
        _ ≤ u ^ 2 * (u * ApproximateQuadraticForm κ θ (d i) (d i)) := mul_le_mul d1 mul_106 (mul_nonneg (pos _).le (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring) q0
    have := val none none (some k) (some i) (by
      rw [h0, mul_one, mul_one]
      calc _ ≤ u * ApproximateQuadraticForm κ θ (d i) (d i) * χ (some i) := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (pos _).le
        _ = u * (χ (some i) * ApproximateQuadraticForm κ θ (d i) (d i)) := by ring
        _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left scaled_product_le_scaled_sq u0.le
        _ = _ := by ring)
    omega

theorem exponential_eigenvector_bound (S : PolynomialExpressionBound κ θ bs a ψ h g) {B : ℝ} (constantZero_1 : 0 ≤ B) (hB : ∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ B)
    (cd : (Fintype.card ι : ℝ) + 1 ≤ u) {e : G →ₗ[ℝ] G} (he : ∀ (c : ℝ) v, ⁅h, v⁆ = c • v → e v = Real.exp c • v) (i : ι) :
    ApproximateQuadraticForm κ θ (e (bs i)) (e (bs i)) ≤ u ^ 6 * B := by
  have u0 : 0 < u := by linarith
  obtain ⟨v, e0, m, o, q⟩ := quadratic_form_orthogonal_sum C S.F S.D (ultrametric_theta_torsion_criterion C S.F S.D) (bs i)
  have e1 : e (bs i) = ∑ c ∈ Finset.univ.image a, Real.exp (ψ c) • v c := by
    rw [← e0, map_sum]
    exact Finset.sum_congr rfl fun c _ => he _ _ (S.ac c _ (m c))
  rw [e1, q]
  refine (Finset.sum_le_card_nsmul _ _ (u ^ 5 * B) fun c hc => ?_).trans ?_
  · have k := o c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    replace m := (m (a j)).1
    generalize v (a j) = w at k m
    rcases (C.dot_mul_vec_nonneg_of_mem w).eq_or_lt with z | z
    · rw [← z, mul_zero]
      positivity
    refine le_of_mul_le_mul_right ?_ z
    have shifted_commutator_sandwich_eq_zero : Real.exp (ψ (a j)) * ApproximateQuadraticForm κ θ w w = ∑ l, Real.exp (ψ (a j)) * (bs.repr w l * ApproximateQuadraticForm κ θ (bs l) (bs i)) := by
      rw [← k, ← Finset.mul_sum]
      conv_lhs => rw [← bs.sum_repr w, LinearMap.map_sum₂]
      simp only [LinearMap.map_smul₂, smul_eq_mul]
    have mul_106 : ∀ l ∈ Finset.univ, (Real.exp (ψ (a j)) * (bs.repr w l * ApproximateQuadraticForm κ θ (bs l) (bs i))) ^ 2 ≤ u ^ 3 * B * ApproximateQuadraticForm κ θ w w :=
      fun l _ => by
        by_cases n : bs.repr w l = 0
        · rw [n, zero_mul, mul_zero, zero_pow two_ne_zero]
          positivity
        have p := (pos (some l)).le
        have r1 := sq_le_sq' (abs_le.1 (up l i)).1 (abs_le.1 (up l i)).2
        have r2 := Real.exp_le_exp.2 (S.mono (i := some l) (mem_orbit_chart_family_iff.1 m l n))
        calc _ = Real.exp (ψ (a j)) ^ 2 * bs.repr w l ^ 2 * ApproximateQuadraticForm κ θ (bs l) (bs i) ^ 2 := by ring
          _ ≤ Real.exp (ψ (a (some l))) ^ 2 * bs.repr w l ^ 2 * (u * χ (some l)) ^ 2 := by gcongr
          _ = u ^ 2 * (Real.exp (ψ (a (some l))) ^ 2 * χ (some l)) * (χ (some l) * bs.repr w     l ^ 2) := by ring
          _ ≤ u ^ 2 * B * (u * ApproximateQuadraticForm κ θ w w) := 
            mul_le_mul (mul_le_mul_of_nonneg_left (hB _) (sq_nonneg _)) (lo _ _) (by positivity) (by positivity)
          _ = _ := by ring
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Finset.sum_le_card_nsmul _ _ _ mul_106
    have h_loc_14641 : (Fintype.card ι : ℝ) ≤ u := by linarith
    rw [nsmul_eq_mul, Finset.card_univ] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    calc _ = (Real.exp (ψ (a j)) * ApproximateQuadraticForm κ θ w w) ^ 2 := by ring
      _ ≤ Fintype.card ι * (Fintype.card ι * (u ^ 3 * B *      ApproximateQuadraticForm κ θ w w)) := by
        rw [shifted_commutator_sandwich_eq_zero]
        exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection (Nat.cast_nonneg _))
      _ ≤ u * (u * (u ^ 3 * B * ApproximateQuadraticForm κ θ w w)) := by gcongr
      _ = _ := by ring
  · have : ((Finset.univ.image a).card : ℝ) ≤ u := le_trans (by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_univ.trans Fintype.card_option)) cd
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)

end finite_scale_index.N.A
