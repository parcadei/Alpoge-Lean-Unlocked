import P.EventuallyMapNeZero_M51856

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.fib_100.PolynomialDifferential_1
open Matrix Complex Set Filter Topology MvPolynomial Metric finite_scale_index.RationalBoxApproximation
open SiegelGeometry (HomogeneousEliminationData)
variable {D D' E : IsHypersurfacePresentation} {κ κ' : Type} {M k j : ℕ} {Λ : Subgroup (matrix_transformation_group D.n)} {Λ' : Subgroup (matrix_transformation_group D'.n)}

theorem exists_extension_matrix_data [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
    (a : ι → Fin j → κ), ∀ x, eval x P = ∑ i, c i * ∏ l, x (a i l) := by
  have e : ∀ d : P.support, (Σ i, Fin (d.1 i)) ≃ Fin j := fun d => Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finsupp.degree_eq_sum]
    exact by_contra fun z => (mem_support_iff.1 d.2) (h.coeff_eq_zero z))
  refine ⟨P.support, inferInstance, fun d => P.coeff d, fun d l => ((e d).symm l).1, fun x => ?_⟩
  rw [eval_eq', ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun d _ => congrArg _ (((e d).symm.prod_comp fun p => x p.1).trans ?_).symm
  simp [Fintype.prod_sigma]
theorem exists_homogeneous_monomial_sum {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin j → κ) : ∃ H : MvPolynomial κ ℂ, H.IsHomogeneous j ∧
    ∀ x, eval x H = ∑ i, c i * ∏ l, x (a i l) :=
  ⟨∑ i, C (c i) * ∏ l, X (a i l), IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ (fun l => X (a i l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _) _,
    fun x => by simp⟩
theorem exists_uniform_lattice_bound_1 [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ j := by
  obtain ⟨ι, _, c, a, e⟩ := exists_extension_matrix_data h
  refine ⟨∑ i, ‖c i‖ + 1, by positivity, fun x => ?_⟩
  rw [e, add_mul, Finset.sum_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (le_add_of_nonneg_right (by positivity))
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left ((show ∏ l, ‖x (a i l)‖ ≤ ∏ _l : Fin j, ‖x‖ by
    gcongr with l; exact norm_le_pi_norm x _).trans_eq (by simp)) (norm_nonneg _)
theorem homogeneous_relation_matrix [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem definable_coordinate_bounds {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (exi_122 : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 exi_122 (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem exists_monic_division_degree_bound {ε A B p q C : ℝ} (c0 : 0 < C) (exi_122 : 0 < B) (p0 : 0 ≤ p) (h : ε * (A * B) ≤ p * q) (hq : q ≤ C * B) :
    ε / C * A ≤ p := by
  rw [div_mul_eq_mul_div, div_le_iff₀ c0]
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hq p0]) exi_122
theorem exists_bounded_integral_realization {x y : κ → ℂ} {g g' s : ℂ} (x0 : x ≠ 0) (symmetric_shear_conjugation : g ≠ 0) (s0 : s ≠ 0) (h : ∀ i, y i * g' = s * (x i * g)) :
    HomogeneousEliminationData x y := by
  have : g' ≠ 0 := fun z => x0 (_root_.funext fun i => by simpa [z, s0, symmetric_shear_conjugation] using (h i).symm)
  refine ⟨s * g / g', div_ne_zero (mul_ne_zero s0 symmetric_shear_conjugation) this, _root_.funext fun i => ?_⟩
  show y i = s * g / g' * x i
  rw [div_mul_eq_mul_div, eq_div_iff this, h]
  ring
theorem valuation_eval_degree_bound {f : ℂ → κ → ℂ} (g : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ g 0)
    (symmetric_shear_conjugation : g 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * g t) 0 = s * (f 0 i * g 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv g 0 / g 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * g 0 + f 0 i * deriv g 0 = s * (f 0 i * g 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ symmetric_shear_conjugation ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv g 0) symmetric_shear_conjugation
theorem differentiable_at_model_comp {y f} (a : D.PowerSeriesIntegralModel y) (h : D.DifferentiablePointGerm f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem commuting_span_involution_bound {e : ℕ} (x : κ → ℂ) (i c : κ) : ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * x c ^ e := by
  simp [Fin.prod_univ_succ]

variable [Fintype κ] [Fintype κ'] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {θ' : complex_coordinate_condition D'.n ℝ → κ' → ℂ}
theorem exists_veronese_factorization (B : ThetaLevelConditions D M Λ k θ) {e : ℕ} (e0 : 0 < e) : ThetaLevelConditions D M Λ (k * e) fun x (I : Fin e → κ) => ∏ l, θ x (I l) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 e0
  obtain ⟨com_109, m0, ad_cube_apply_eq_ad_apply, mm, exists_valuation_comparison_family⟩ := B.exists_valuation_comparison_family
  refine ⟨⟨mul_pos com_109 e0, m0, ad_cube_apply_eq_ad_apply, mm, fun I => ⟨mul_prod_mem_lie_word_functional (R := dyadic_quadratic_valuation_bound D) fun l _ => (exists_valuation_comparison_family (I l)).1, fun γ g y v => ?_⟩⟩,
    fun y u y' v ⟨s, s0, h⟩ => ?_, fun y a s h => ?_, fun x u => ?_⟩
  · have l : ∀ i, θ (arithmeticAction_1 γ y) i = _ * θ y i := fun i => (exists_valuation_comparison_family i).2 γ g y v
    simp only [l, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  · obtain ⟨c, c0, -⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B u)
    exact B.sep y u y' v (exists_bounded_integral_realization (eventually_map_ne_zero B u) (pow_ne_zero e c0) s0 fun i => (commuting_span_involution_bound _ i c).symm.trans
      ((congrFun h (Fin.cons i fun _ => c)).trans (congrArg (s * ·) (commuting_span_involution_bound _ i c))))
  · obtain ⟨c, c0, -⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B (a.2.1 0 (mem_ball_self one_pos)))
    exact B.scalar_eq_zero_of_tangent_relation y a _ (valuation_eval_degree_bound (fun t => θ (y t) c ^ e) (fun i => differentiable_at_model_comp a (exists_valuation_comparison_family i).1.1) ((differentiable_at_model_comp a (exists_valuation_comparison_family c).1.1).pow e)
      (pow_ne_zero e c0) fun i => by simpa only [commuting_span_involution_bound] using h (Fin.cons i fun _ => c))
  obtain ⟨j, h, eventually_eq_of_equal_invariants, h1, h2, h3⟩ := B.homogeneous_dehomogenization_bound x u
  obtain ⟨ι, _, c, a, n⟩ := exists_extension_matrix_data h1
  obtain ⟨H, H1, H2⟩ := exists_homogeneous_monomial_sum (fun I : Fin (e + 1) → ι => ∏ r, c (I r)) fun I l r => a (I r) l
  have binary_cubic_covariant : ∀ x : κ → ℂ, eval (fun I => ∏ l, x (I l)) H = eval x h ^ (e + 1) := fun x => by
    rw [H2, n, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib, Finset.prod_comm]
  refine ⟨j, H, eventually_eq_of_equal_invariants, H1, (binary_cubic_covariant _).trans_ne (pow_ne_zero _ h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w _ => b.2.2 y v (definable_coordinate_bounds e0.ne' ε0 (by positivity) (norm_nonneg _) ?_) (eventually_map_ne_zero B v)⟩⟩
  obtain ⟨c, -, c1⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B v)
  rw [← norm_pow (eval _ _), ← binary_cubic_covariant, pow_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) ε0.le) w
  exact (pow_le_pow_left₀ (norm_nonneg _) c1 _).trans (le_of_eq_of_le (by simp)
    (norm_le_pi_norm (fun I : Fin (e + 1) → κ => ∏ l, θ y (I l)) fun _ => c))
theorem exists_uniform_valuation_bound_of_is_algebraic (B : ThetaLevelConditions D M Λ k θ) {x} (u : x ∈ D.X) : ∃ j, 0 < j ∧ ∀ n J, 0 < n → J = j * n → ∃ h : MvPolynomial κ ℂ,
    h.IsHomogeneous J ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X, ε * ‖θ y‖ ^ J ≤ ‖eval (θ y) h‖ → y ∈ mem_of_iterate_smul_relation Λ K := by
  obtain ⟨j, h, eventually_eq_of_equal_invariants, h1, h2, h3⟩ := B.homogeneous_dehomogenization_bound x u
  refine ⟨j, eventually_eq_of_equal_invariants, ?_⟩
  rintro n _ n0 rfl
  exact ⟨h ^ n, h1.pow n, (map_pow _ h n).trans_ne (pow_ne_zero n h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w => b.2.2 y v (definable_coordinate_bounds n0.ne' ε0 (by positivity) (norm_nonneg _)
      (by rwa [map_pow, norm_pow, pow_mul] at w)) (eventually_map_ne_zero B v)⟩⟩

def IsScaledOrthogonalProjection (E D : IsHypersurfacePresentation) (p : Fin D.n → Fin E.n) : Prop :=
  ∀ z ∈ E.X, (fun i => z (p i)) ∈ D.X ∧ (fun i => E.co E.y₀ z (p i)) = D.co D.y₀ fun i => z (p i)
theorem IsScaledOrthogonalProjection.dyadic_quadratic_valuation_bound {p} (h : IsScaledOrthogonalProjection E D p) {f} (a : f ∈ D.affine_pullback_mem) : (fun z => f fun i => z (p i)) ∈ dyadic_quadratic_valuation_bound E :=
  let ⟨⟨φ, a1, a2⟩, C, k, a3⟩ := a
  ⟨⟨fun ξ => φ fun i => ξ (p i), a1.comp (differentiable_pi.2 fun i => differentiable_apply (p i)).differentiableOn
    (forall_mem_image.2 fun z u => ⟨_, (h z u).1, (h z u).2.symm⟩), fun z u => (a2 _ (h z u).1).trans
      (congrArg φ (h z u).2.symm)⟩, |C|, k, fun z u => (a3 _ (h z u).1).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (p i))) k) (by positivity) (abs_nonneg C))⟩
theorem IsScaledOrthogonalProjection.scalar_eq_zero_of_tangent_relation {p} (h : IsScaledOrthogonalProjection E D p) (B : ThetaLevelConditions D M Λ k θ) {z} (a : E.PowerSeriesIntegralModel z) {s : ℂ} (hd : ∀ i,
    deriv (fun t => θ (fun i => z t (p i)) i) 0 = s * θ (fun i => z 0 (p i)) i) (i) :
    deriv (fun t => E.co E.y₀ (z t) (p i)) 0 = 0 := by
  have e := fun i t u => congrFun (h _ (a.2.1 t u)).2 i
  by_cases c : ∃ t ∈ ball (0 : ℂ) 1, (fun i => z t (p i)) ≠ fun i => z 0 (p i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) (e i))).trans (B.scalar_eq_zero_of_tangent_relation (fun t i => z t (p i))
      ⟨fun j => (a.1 (p j)).congr fun t u => (e j t u).symm, fun t u => (h _ (a.2.1 t u)).1, c⟩ s hd i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => (e i t u).trans
      (congrArg (D.co D.y₀ · i) (by_contra fun n => c ⟨t, u, n⟩)))).trans (deriv_const 0 (D.co D.y₀ (fun i => z 0 (p i)) i))

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem frame_matrix_inl {R : Type} (x : complex_coordinate_condition D.n R) (x' : complex_coordinate_condition D'.n R) : (fun i => thi_100 e x x' (e (.inl i))) = x :=
  _root_.funext fun i => by simp [thi_100]
theorem frame_right_apply {R : Type} (x : complex_coordinate_condition D.n R) (x' : complex_coordinate_condition D'.n R) : (fun i => thi_100 e x x' (e (.inr i))) = x' :=
  _root_.funext fun i => by simp [thi_100]
theorem frame_coordinates_surjective (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (z : complex_coordinate_condition E.n ℝ) : ∃ x x', z = thi_100 e x x' :=
  ⟨fun i => z (e (.inl i)), fun i => z (e (.inr i)), _root_.funext (e.surjective.forall.2 (Sum.rec (fun i => by simp [thi_100])
    fun i => by simp [thi_100]))⟩
omit [Fintype κ] [Fintype κ'] in
theorem frame_product_coordinates (x x') : exists_generators_with_coordinate_ratios e θ θ' (thi_100 e x x') = fun p => θ x p.1 * θ' x' p.2 := _root_.funext fun p => by
  rw [exists_generators_with_coordinate_ratios, frame_matrix_inl, frame_right_apply]
theorem map_block_diagonal_adjoint (R : Type) [CommRing R] (A : transform_compatible D.n ℤ) (B : transform_compatible D'.n ℤ) :
    (block_diagonal_adjoint e A B).map (Int.cast : ℤ → R) = block_diagonal_adjoint e (A.map Int.cast) (B.map Int.cast) := by
  simp [block_diagonal_adjoint, submatrix_map, fromBlocks_map, ← submatrix_map, Matrix.map_zero _ Int.cast_zero]
theorem arithmetic_action_block_diagonal {γ : matrix_transformation_group E.n} {a : matrix_transformation_group D.n} {b : matrix_transformation_group D'.n} (h : γ.1 = block_diagonal_adjoint e a.1 b.1) (x x') :
    arithmeticAction_1 γ (thi_100 e x x') = thi_100 e (arithmeticAction_1 a x) (arithmeticAction_1 b x') := by
  rw [arithmeticAction_1, h, map_block_diagonal_adjoint, block_diagonal_adjoint, reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]
  exact congrArg (· ∘ e.symm) (congrArg₂ Sum.elim
    ((congrArg₂ (· + ·) (congrArg _ (frame_matrix_inl x x')) (zero_mulVec _)).trans (add_zero _))
    ((congrArg₂ (· + ·) (zero_mulVec _) (congrArg _ (frame_right_apply x x'))).trans (zero_add _)))
theorem weighted_derivative_sequence (lp : analytic_polynomial_condition_17) (p : analytic_polynomial_principle e) : (IsScaledOrthogonalProjection E D fun i => e (.inl i)) ∧ IsScaledOrthogonalProjection E D' fun i => e (.inr i) := by
  refine ⟨fun z u => ?_, fun z u => ?_⟩ <;> obtain ⟨x, x', rfl⟩ := frame_coordinates_surjective e z <;> obtain ⟨a, b⟩ := (p.2.1 x x').1 u <;>
    simp only [((lp D D' E e p).2.2 x a x' b).1, frame_matrix_inl, frame_right_apply, a, b, and_self]
theorem rel_index_bound_and_finite_cover (lp : analytic_polynomial_condition_17) (p : analytic_polynomial_principle e) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (f : coordinate_expansion_condition D M Λ) (f' : coordinate_expansion_condition D' M Λ') : ∃ G, coordinate_expansion_condition E M G ∧
    ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = block_diagonal_adjoint e a.1 b.1 := by
  obtain ⟨l, c, -⟩ := lp D D' E e p
  choose g hg using c
  let φ : D.norm_kronecker_eq_mul M × D'.norm_kronecker_eq_mul M →* E.norm_kronecker_eq_mul M := MonoidHom.mk' (fun q => ⟨g q.1 q.2, (l M _ ad_cube_apply_eq_ad_apply).2 ⟨_, q.1.2, _, q.2.2, hg _ _⟩⟩)
    fun q q' => Subtype.ext (Units.ext (by simp [hg, block_diagonal_adjoint, submatrix_mul_equiv, fromBlocks_multiply]))
  have s : Function.Surjective φ := fun γ => by
    obtain ⟨a, a1, b, evr_100, h⟩ := (l M γ.1 ad_cube_apply_eq_ad_apply).1 γ.2
    exact ⟨(⟨a, a1⟩, ⟨b, evr_100⟩), Subtype.ext (Units.ext ((hg a b).trans h.symm))⟩
  have : (((Λ.subgroupOf (D.norm_kronecker_eq_mul M)).prod (Λ'.subgroupOf (D'.norm_kronecker_eq_mul M))).map φ).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (by
      rw [Subgroup.index_prod]
      exact mul_ne_zero f.2.index_ne_zero f'.2.index_ne_zero) (Subgroup.index_map_dvd _ s)⟩
  refine ⟨(((Λ.subgroupOf (D.norm_kronecker_eq_mul M)).prod (Λ'.subgroupOf (D'.norm_kronecker_eq_mul M))).map φ).map (E.norm_kronecker_eq_mul M).subtype,
    ⟨Subgroup.map_subtype_le _, Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ _)⟩, fun γ => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨q, u, rfl⟩, rfl⟩
    exact ⟨_, u.1, _, u.2, hg _ _⟩
  · rintro ⟨a, a1, b, evr_100, h⟩
    exact ⟨_, ⟨(⟨a, f.1 a1⟩, ⟨b, f'.1 evr_100⟩), ⟨a1, evr_100⟩, rfl⟩, Units.ext ((hg a b).trans h.symm)⟩
theorem frame_matrix_mul_mem_of_generators (lp : analytic_polynomial_condition_17) (p : analytic_polynomial_principle e) {G} (l : ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = block_diagonal_adjoint e a.1 b.1) {S S' T x x'}
    (a : x ∈ mem_of_iterate_smul_relation Λ S) (b : x' ∈ mem_of_iterate_smul_relation Λ' S') (h : ∀ y ∈ S, ∀ y' ∈ S', thi_100 e y y' ∈ T) : thi_100 e x x' ∈ mem_of_iterate_smul_relation G T := by
  obtain ⟨α, a1, y, a2, rfl⟩ := a
  obtain ⟨β, evr_100, y', blm_100, rfl⟩ := b
  obtain ⟨γ, g⟩ := (lp D D' E e p).2.1 α β
  exact ⟨γ, (l γ).2 ⟨α, a1, β, evr_100, g⟩, _, h y a2 y' blm_100, (arithmetic_action_block_diagonal g y y').symm⟩
theorem exists_combined_theta_data (lp : analytic_polynomial_condition_17) (p : analytic_polynomial_principle e) (B : ThetaLevelConditions D M Λ k θ) (B' : ThetaLevelConditions D' M Λ' k θ') :
    ∃ G, ThetaLevelConditions E M G k (exists_generators_with_coordinate_ratios e θ θ') := by
  obtain ⟨com_109, m0, ad_cube_apply_eq_ad_apply, mm, exists_valuation_comparison_family⟩ := B.exists_valuation_comparison_family
  have h_loc_15331 := B'.exists_valuation_comparison_family.2.2.2.2
  obtain ⟨G, g1, g2⟩ := rel_index_bound_and_finite_cover lp p ad_cube_apply_eq_ad_apply mm B'.exists_valuation_comparison_family.2.2.2.1
  obtain ⟨p1, p2⟩ := weighted_derivative_sequence lp p
  have all : ∀ {Q : complex_coordinate_condition E.n ℝ → Prop}, (∀ x ∈ D.X, ∀ x' ∈ D'.X, Q (thi_100 e x x')) → ∀ z ∈ E.X, Q z := fun h z u => by
    obtain ⟨x, x', rfl⟩ := frame_coordinates_surjective e z
    exact h x ((p.2.1 x x').1 u).1 x' ((p.2.1 x x').1 u).2
  refine ⟨G, ⟨com_109, m0, ad_cube_apply_eq_ad_apply, g1, fun I => ⟨mul_mem (p1.dyadic_quadratic_valuation_bound (exists_valuation_comparison_family I.1).1) (p2.dyadic_quadratic_valuation_bound (h_loc_15331 I.2).1), fun γ g => all fun x u x' u' => ?_⟩⟩,
    all fun x u x' u' => all fun y v y' v' ⟨s, s0, h⟩ => ?_, fun z a s h => ?_, all fun x u x' u' => ?_⟩
  · obtain ⟨a, a1, b, evr_100, g⟩ := (g2 γ).1 g
    have l : θ (arithmeticAction_1 a x) I.1 = _ * θ x I.1 := (exists_valuation_comparison_family I.1).2 a a1 x u
    have l' : θ' (arithmeticAction_1 b x') I.2 = _ * θ' x' I.2 := (h_loc_15331 I.2).2 b evr_100 x' u'
    simp only [arithmetic_action_block_diagonal g, frame_product_coordinates, analytic_on_complex_ball.local_parameter, g, map_block_diagonal_adjoint, ((lp D D' E e p).2.2 x u x' u').2, l, l']
    ring
  · rw [frame_product_coordinates, frame_product_coordinates] at h
    obtain ⟨c, c0, -⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B u)
    obtain ⟨c', h_loc_2249, -⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B' u')
    exact frame_matrix_mul_mem_of_generators lp p (fun γ => (lp D D' E e p).1 M γ ad_cube_apply_eq_ad_apply) (B.sep x u y v (exists_bounded_integral_realization (g' := θ' y' c') (eventually_map_ne_zero B u) h_loc_2249 s0 fun i =>
      congrFun h (i, c'))) (B'.sep x' u' y' v'
      (exists_bounded_integral_realization (eventually_map_ne_zero B' u') c0 s0 fun i => (mul_comm _ (θ y c)).trans ((congrFun h (c, i)).trans (congrArg (s * ·) (mul_comm _ _)))))
      fun _ a _ b => congrArg₂ (thi_100 e) a b
  · have o := a.2.1 0 (mem_ball_self one_pos)
    obtain ⟨c, c0, -⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B (p1 _ o).1)
    obtain ⟨c', h_loc_2249, -⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B' (p2 _ o).1)
    have d := fun i => differentiable_at_model_comp a (p1.dyadic_quadratic_valuation_bound (exists_valuation_comparison_family i).1).1
    have d' := fun i => differentiable_at_model_comp a (p2.dyadic_quadratic_valuation_bound (h_loc_15331 i).1).1
    exact e.surjective.forall.2 (Sum.rec (p1.scalar_eq_zero_of_tangent_relation B a (valuation_eval_degree_bound _ d (d' c') h_loc_2249 fun i => h (i, c')))
      (p2.scalar_eq_zero_of_tangent_relation B' a (valuation_eval_degree_bound _ d' (d c) c0 fun i => by simpa only [exists_generators_with_coordinate_ratios, mul_comm (θ _ c)] using h (c, i))))
  obtain ⟨j, eventually_eq_of_equal_invariants, f⟩ := exists_uniform_valuation_bound_of_is_algebraic B u
  obtain ⟨j', h_ne_zero_2, f'⟩ := exists_uniform_valuation_bound_of_is_algebraic B' u'
  obtain ⟨h, h1, h2, h3⟩ := f j' _ h_ne_zero_2 rfl
  obtain ⟨h', h_loc_21736, h2', h_loc_24669⟩ := f' j _ eventually_eq_of_equal_invariants (mul_comm j j')
  obtain ⟨ι, _, c, a, n⟩ := exists_extension_matrix_data h1
  obtain ⟨ι', _, c', a', n'⟩ := exists_extension_matrix_data h_loc_21736
  obtain ⟨H, H1, H2⟩ := exists_homogeneous_monomial_sum (fun I : ι × ι' => c I.1 * c' I.2) fun I l => (a I.1 l, a' I.2 l)
  have binary_cubic_covariant : ∀ y y', eval (exists_generators_with_coordinate_ratios e θ θ' (thi_100 e y y')) H = eval (θ y) h * eval (θ' y') h' := fun y y' => by
    rw [H2, n, n', Fintype.sum_mul_sum, Fintype.sum_prod_type, frame_product_coordinates]
    simp only [Finset.prod_mul_distrib, mul_mul_mul_comm (c _)]
  obtain ⟨C, C0, hC⟩ := exists_uniform_lattice_bound_1 h1
  obtain ⟨C', C0', hC'⟩ := exists_uniform_lattice_bound_1 h_loc_21736
  refine ⟨_, H, mul_pos eventually_eq_of_equal_invariants h_ne_zero_2, H1, (binary_cubic_covariant x x').trans_ne (mul_ne_zero h2 h2'), fun ε ε0 => ?_⟩
  obtain ⟨K, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := h3 _ (div_pos ε0 C0')
  obtain ⟨K', k1', ad_inclusion_eq, h_arg_11510⟩ := h_loc_24669 _ (div_pos ε0 C0)
  refine ⟨(fun q => thi_100 e q.1 q.2) '' K ×ˢ K', forall_mem_image.2 fun q v => (p.2.1 _ _).2 ⟨shifted_commutator_sandwich_eq_zero v.1, k1' v.2⟩,
    (mul_106.prod ad_inclusion_eq).image (continuous_pi (e.surjective.forall.2 (Sum.rec (fun i => by simp only [congrFun (frame_matrix_inl _ _)]; fun_prop)
      fun i => by simp only [congrFun (frame_right_apply _ _)]; fun_prop))), all fun y v y' v' w _ => ?_⟩
  obtain ⟨i, -, ist_101⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B v)
  obtain ⟨i', -, h_loc_7965⟩ := homogeneous_relation_matrix (eventually_map_ne_zero B' v')
  have w' : ε * (‖θ y‖ ^ (j * j') * ‖θ' y'‖ ^ (j * j')) ≤ ‖eval (θ y) h‖ * ‖eval (θ' y') h'‖ := by
    rw [← norm_mul, ← binary_cubic_covariant, ← mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ε0.le) w
    rw [frame_product_coordinates]
    exact (mul_le_mul ist_101 h_loc_7965 (norm_nonneg _) (norm_nonneg _)).trans ((norm_mul _ _).ge.trans
      (norm_le_pi_norm (fun p : κ × κ' => θ y p.1 * θ' y' p.2) (i, i')))
  exact frame_matrix_mul_mem_of_generators lp p g2 (ad_mul_vec_eq_inclusion_mul_ad_mul_projection y v (exists_monic_division_degree_bound C0' (pow_pos (norm_pos_iff.2 (eventually_map_ne_zero B' v')) _) (norm_nonneg _) w' (hC' _)))
    (h_arg_11510 y' v' (exists_monic_division_degree_bound C0 (pow_pos (norm_pos_iff.2 (eventually_map_ne_zero B v)) _) (norm_nonneg _)
      (by rwa [mul_comm (_ ^ _), mul_comm ‖_‖] at w') (hC _))) fun a s b t => ⟨(a, b), ⟨s, t⟩, rfl⟩
theorem coefficient_ratio_formula (lp : analytic_polynomial_condition_17) : theta_level_product_condition := fun _ _ _ _ p _ _ _ k k' _ _ _ _ _ _ B B' =>
  exists_combined_theta_data lp p (exists_veronese_factorization B B'.exists_valuation_comparison_family.1) (mul_comm k' k ▸ exists_veronese_factorization B' B.exists_valuation_comparison_family.1 :)

end finite_scale_index.fib_100.PolynomialDifferential_1
