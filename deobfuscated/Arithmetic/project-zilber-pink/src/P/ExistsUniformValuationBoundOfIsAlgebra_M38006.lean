import P.ScaledSpanPowMulMem_M85523
import P.ExistsUniformValuationBoundOfIsAlgebra_M37443
import P.ValuationNeighborhoodCondition_M17130

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PolynomialMethods.U.ProjectivePolynomial
open finite_scale_index finite_scale_index.fib_100.BoundedMatrixComparison Matrix MvPolynomial Function
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
variable {D E E' : IsHypersurfacePresentation} {j : ℕ} {κ : Type}
section
variable (u : Fin j → κ → ℂ) (c : Fin j → κ)
theorem valuation_of_transcendence_basis (i t) : ∏ l, u l (update c i t l) = (∏ l ∈ Finset.univ.erase i, u l (c l)) * u i t := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem matrix_comparison_of_valuative_condition (c' : Fin j → κ) : (∏ l, u l (c' l)) * (∏ l, u l (c l)) ^ j = (∏ l, u l (c l)) * ∏ i, ∏ l, u l (update c i (c' i) l) := by
  rw [← Finset.prod_mul_distrib, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [valuation_of_transcendence_basis, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; ring
variable {u}
theorem exists_bounded_integral_realization {v : Fin j → κ → ℂ} (h : ∀ i, HomogeneousEliminationData (u i) (v i)) : HomogeneousEliminationData (fun c : Fin j → κ => ∏ i, u i (c i)) fun c => ∏ i, v i (c i) := by
  choose s n h using h
  exact ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => n i, funext fun c => by simp [h, Finset.prod_mul_distrib]⟩
end
theorem lifted_constraint_subspace [Fintype κ] {A B : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯) {Y : Set B} {π : B → Fin j → A}
    (h : ∀ z ∈ Y, ∀ i, π z i ∈ X) (h' : ∀ p, (∀ i, p i ∈ X) → ∃ z ∈ Y, π z = p) :
    ∃ h_arg_14064, SiegelGeometry.F.ProjectiveImageCriterion Y (fun z (c : Fin j → κ) => ∏ i, θ (π z i) (c i)) h_arg_14064 := by
  classical
  refine ⟨Finset.univ.image fun p : (Fin j → κ) × (Fin j → 𝒯) => insert p.1 (Finset.univ.biUnion fun i => (p.2 i).1.image (update p.1 i)),
    fun z a => ?_, fun z a => ?_, ?_⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    exact ne_iff.2 ⟨c, Finset.prod_ne_zero_iff.2 fun i _ => n i⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    choose T t k using fun i => m.exists_bounded_eliminant_of_invariant_family _ (h z a i)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (c, fun i => ⟨T i, t i⟩)), Finset.prod_ne_zero_iff.2 fun d o => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at o
    rcases o with rfl | ⟨i, -, s, o, rfl⟩
    · exact Finset.prod_ne_zero_iff.2 fun i _ => n i
    · rw [valuation_of_transcendence_basis fun i => θ (π z i)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n i) (Finset.prod_ne_zero_iff.1 (k i) s o)
  · rintro x - ⟨_, o, k⟩ r
    obtain ⟨⟨c, T⟩, -, rfl⟩ := Finset.mem_image.1 o
    rw [Finset.prod_ne_zero_iff] at k
    have n := k c (Finset.mem_insert_self _ _)
    choose p a s s0 hs using fun i => m.image (x ∘ update c i) (ne_iff.2 ⟨c i, by simpa using n⟩)
      ⟨_, (T i).2, Finset.prod_ne_zero_iff.2 fun t o => k _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩))⟩ fun l P q v => (eval_rename _ _ _).symm.trans
      (r l _ q.rename_isHomogeneous fun z b => by
        rw [eval_rename, show (fun c : Fin j → κ => ∏ i, θ (π z i) (c i)) ∘ update c i = (∏ l ∈ Finset.univ.erase i, θ (π z l) (c l)) • θ (π z i) from
          _root_.funext (valuation_of_transcendence_basis (fun i => θ (π z i)) c i), BoundedIntegralSolution.homogeneous_ideal_vanishes_smul q, v _ (h z b i), mul_zero])
    obtain ⟨z, b, rfl⟩ := h' p a
    refine ⟨z, b, x c * (∏ i, s i) / x c ^ j, div_ne_zero (mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => s0 i)) (pow_ne_zero _ n),
      _root_.funext fun d => ?_⟩
    have q := IsHomogeneous.prod Finset.univ _ _ fun i _ => isHomogeneous_X ℂ (update c i (d i))
    rw [Fin.sum_const, smul_eq_mul, mul_one] at q
    have := r _ _ (((isHomogeneous_X ℂ d).mul (isHomogeneous_X_pow c j)).sub ((isHomogeneous_X ℂ c).mul q)) fun z _ => by simp only [map_sub, map_mul, map_pow, map_prod, eval_X, matrix_comparison_of_valuative_condition (fun i => θ (π z i)), sub_self]
    simp only [map_sub, map_mul, map_pow, map_prod, eval_X, sub_eq_zero, show ∀ i, x (update c i (d i)) = s i * θ (π z i) (d i) from
      fun i => congrFun (hs i) _, Finset.prod_mul_distrib] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← this, mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
theorem exists_homogeneous_tensor_poly [Fintype κ] {m : ℕ} {Q : MvPolynomial κ ℂ} {R : MvPolynomial (Fin j → κ) ℂ} (q : Q.IsHomogeneous m) (r : R.IsHomogeneous m) :
    ∃ H : MvPolynomial (Fin (j + 1) → κ) ℂ, H.IsHomogeneous m ∧
      ∀ x x', eval (fun c => x (c 0) * x' (Fin.tail c)) H = eval x Q * eval x' R := by
  obtain ⟨ι, _, c, a, h⟩ := fib_100.PolynomialDifferential_1.exists_extension_matrix_data q
  obtain ⟨ι', _, c', a', h'⟩ := fib_100.PolynomialDifferential_1.exists_extension_matrix_data r
  obtain ⟨H, k, e⟩ := fib_100.PolynomialDifferential_1.exists_homogeneous_monomial_sum (fun p : ι × ι' => c p.1 * c' p.2) fun p l => (Fin.cons (a p.1 l) (a' p.2 l) : Fin (j + 1) → κ)
  refine ⟨H, k, fun x x' => ?_⟩
  simp only [e, h, h', Fin.cons_zero, Fin.tail_cons, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib, mul_mul_mul_comm]

section
variable (e : Fin j × Fin D.n ≃ Fin E.n)
def block_diagonal_adjoint {R : Type} (p : Fin j → complex_coordinate_condition D.n R) : complex_coordinate_condition E.n R := fun k => p (e.symm k).1 (e.symm k).2
def TupleClosureAxioms : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (block_diagonal_adjoint e x) *ᵥ block_diagonal_adjoint e y = block_diagonal_adjoint e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, block_diagonal_adjoint e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = block_diagonal_adjoint e fun _ => D.y₀
def exists_combined_theta_data (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (z : complex_coordinate_condition E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
theorem block_diagonal_adjoint_apply {R : Type} (p : Fin j → complex_coordinate_condition D.n R) (i a) : block_diagonal_adjoint e p (e (i, a)) = p i a := by simp [block_diagonal_adjoint]
theorem exists_block_coordinates {R : Type} (z : complex_coordinate_condition E.n R) : ∃ p, z = block_diagonal_adjoint e p := ⟨fun i a => z (e (i, a)), funext fun k => by simp [block_diagonal_adjoint]⟩
theorem theta_block_diagonal_eq_prod (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (p) : exists_combined_theta_data e θ (block_diagonal_adjoint e p) = fun c => ∏ i, θ (p i) (c i) := funext fun c => by simp only [exists_combined_theta_data, block_diagonal_adjoint_apply]
theorem TupleClosureAxioms.c (h : TupleClosureAxioms e) (k l m) : E.L.c k l m = 0 ∨ ∃ a b d, E.L.c k l m = D.L.c a b d := by
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
  obtain ⟨⟨i', b⟩, rfl⟩ := e.surjective l
  obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective m
  have s : ∀ i a, block_diagonal_adjoint e (Pi.single i (Pi.single a (1 : ℤ))) = Pi.single (e (i, a)) 1 := fun i a => funext (e.surjective.forall.2 fun p => by
    rw [block_diagonal_adjoint_apply]; simp only [Pi.single_apply, ite_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, ite_and, Pi.zero_apply])
  have t : ∀ {n} (L : IntegralLieBracket n) a b d, (ad L ℤ (Pi.single a 1) *ᵥ Pi.single d 1) b = L.c a b d := fun L a b d => by
    simp [ad, Pi.single_apply, -zsmul_eq_mul]
  have := congrFun (h.1 ℤ (Pi.single i (Pi.single a 1)) (Pi.single i'' (Pi.single d 1))) (e (i', b))
  rw [s, s, t, block_diagonal_adjoint_apply] at this
  by_cases o : i' = i
  · by_cases o' : i' = i''
    · exact .inr ⟨a, b, d, by rw [this, ← o, ← o', Pi.single_eq_same, Pi.single_eq_same, t]⟩
    · exact .inl (by rw [this, Pi.single_eq_of_ne o', mulVec_zero]; rfl)
  · exact .inl (by rw [this, Pi.single_eq_of_ne o, L.ad_zero_2, zero_mulVec]; rfl)
def exists_uniform_bound_of_small_sq_integral : Fin D.n ⊕ Fin E.n ≃ Fin (j + 1) × Fin D.n where
  toFun := Sum.elim (fun a => (0, a)) fun k => ((e.symm k).1.succ, (e.symm k).2)
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (e (i, p.2))) p.1
  left_inv := by rintro (a | k) <;> simp
  right_inv := by rintro ⟨i, a⟩; cases i using Fin.cases <;> simp
variable (e' : Fin (j + 1) × Fin D.n ≃ Fin E'.n)
theorem block_diagonal_eq_head_tail {R : Type} (p : Fin (j + 1) → complex_coordinate_condition D.n R) : block_diagonal_adjoint e' p = bound_succ_of_transfer ((exists_uniform_bound_of_small_sq_integral e).trans e') (p 0) (block_diagonal_adjoint e (Fin.tail p)) :=
  ext_sum_coordinates ((exists_uniform_bound_of_small_sq_integral e).trans e') (fun _ => by rw [transfer_eval_product_index]; exact block_diagonal_adjoint_apply _ _ _ _) fun _ => by rw [transfer_eval_product_index]; exact block_diagonal_adjoint_apply _ _ _ _
theorem block_adjoint_cons {R : Type} (x : complex_coordinate_condition D.n R) (p) : bound_succ_of_transfer ((exists_uniform_bound_of_small_sq_integral e).trans e') x (block_diagonal_adjoint e p) = block_diagonal_adjoint e' (Fin.cons x p) := (block_diagonal_eq_head_tail e e' (Fin.cons x p)).symm
variable {e e'}
theorem TupleClosureAxioms.prod_map_permuted_ratio (h : TupleClosureAxioms e) : fib_100.analytic_polynomial_principle ((exists_uniform_bound_of_small_sq_integral e).trans e') ↔ TupleClosureAxioms e' := by
  refine ⟨fun k => ⟨fun R _ x y => ?_, fun p => ?_, ?_⟩, fun k => ⟨fun R _ x x' => toLin'.injective (LinearMap.ext fun y => ?_), fun x x' => ?_, ?_⟩⟩
  · rw [block_diagonal_eq_head_tail e, block_diagonal_eq_head_tail e, block_diagonal_eq_head_tail e, ad_pair_apply k, h.1]; rfl
  · rw [block_diagonal_eq_head_tail e, mem_product_domain_iff k, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [block_diagonal_eq_head_tail e, product_chart_basepoint k, h.2.2]; rfl
  · obtain ⟨y, y', rfl⟩ := exists_split_fin_vector ((exists_uniform_bound_of_small_sq_integral e).trans e') y
    obtain ⟨p, rfl⟩ := exists_block_coordinates e x'
    obtain ⟨q, rfl⟩ := exists_block_coordinates e y'
    rw [toLin'_apply, toLin'_apply, block_diagonal_adjoint_eq_pair, block_mul_vec_pair, field_realization_eq_coordinates, block_adjoint_cons, block_adjoint_cons, k.1, block_diagonal_eq_head_tail e, h.1]; rfl
  · obtain ⟨p, rfl⟩ := exists_block_coordinates e x'
    rw [field_realization_eq_coordinates, block_adjoint_cons, k.2.1, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [k.2.2, block_diagonal_eq_head_tail e, h.2.2]; rfl
end
theorem exists_uniform_valuation_bound_of_is_algebraic (D : IsHypersurfacePresentation) (j : ℕ) : ∃ (E : IsHypersurfacePresentation) (e : Fin j × Fin D.n ≃ Fin E.n), TupleClosureAxioms e := by
  induction j with
  | zero =>
    have m : (0 : complex_coordinate_condition 0 ℝ) ∈ homogeneous_system_of_integral_extension ⟨Fin.elim0, (·.elim0), (·.elim0)⟩ := ⟨Subsingleton.elim _ _, by convert PosDef.one (n := Fin 0) (R := ℝ); exact Subsingleton.elim _ _⟩
    exact ⟨⟨0, _, 0, m⟩, Equiv.equivOfIsEmpty _ (Fin 0), fun _ _ _ _ => funext (·.elim0),
      fun p => ⟨fun _ => (·.elim0), fun _ => Set.mem_of_eq_of_mem (funext (·.elim0)) (mem_connectedComponentIn m)⟩, funext (·.elim0)⟩
  | succ j ih =>
    obtain ⟨E, e, h⟩ := ih
    obtain ⟨E', ε, k⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv D E
    exact ⟨E', (exists_uniform_bound_of_small_sq_integral e).symm.trans ε, h.prod_map_permuted_ratio.1 (by rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans])⟩

variable (ch : N.analytic_matrix_condition_17) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (lv : F.CanonicalHeights_1) [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {k M : ℕ} (ad_cube_apply_eq_ad_apply : 3 ∣ M)
include ch cn lv ad_cube_apply_eq_ad_apply
theorem exi_104 (transform_polynomial_pair : ∀ m f, D.OrthogonalTripotentDecomposition M (k * m) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous m ∧ ∀ y ∈ D.X, f y = eval (θ y) P) (j : ℕ) :
    ∀ (E : IsHypersurfacePresentation) (e : Fin j × Fin D.n ≃ Fin E.n), TupleClosureAxioms e → (∀ i, ∀ g ∈ D.affine_pullback_mem, (fun z : complex_coordinate_condition E.n ℝ => g fun a => z (e (i, a))) ∈ E.affine_pullback_mem) ∧
      (∀ m f, E.OrthogonalTripotentDecomposition M (k * m) f → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous m ∧ ∀ z ∈ E.X, f z = eval (exists_combined_theta_data e θ z) P) ∧
      ∀ p q, block_diagonal_adjoint e q ∈ mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul M) {block_diagonal_adjoint e p} ↔ ∀ i, q i ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {p i} := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨(·.elim0), fun m f _ => ⟨C (f 0) * X default ^ m, (isHomogeneous_X_pow _ _).C_mul _, fun z _ => by simp [exists_combined_theta_data, Subsingleton.elim z 0]⟩,
      fun p q => ⟨fun _ => (·.elim0), fun _ => ⟨1, one_mem _, _, rfl, Subsingleton.elim _ _⟩⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := exists_uniform_valuation_bound_of_is_algebraic D j
    obtain ⟨a, b, c⟩ := ih E e h
    have h := h.prod_map_permuted_ratio.2 h'
    refine ⟨fun i g m => ?_, fun m f u => ?_, fun p q => ?_⟩
    · cases i using Fin.cases with
      | zero => exact left_coordinate_pullback_mem h ch m
      | succ i => simpa [exists_uniform_bound_of_small_sq_integral] using right_coordinate_pullback_mem h ch (a i g m)
    · obtain ⟨N, Q, R, ho, q⟩ := BoundedIntegralSolution.separately_polynomial_bound D.X E.X θ (exists_combined_theta_data e θ) (fun p q => f (bound_succ_of_transfer ((exists_uniform_bound_of_small_sq_integral e).trans e') p q)) m m
        (fun q hq => transform_polynomial_pair _ _ (section_pullback_right h ch lv ad_cube_apply_eq_ad_apply u cn hq)) fun p hp => b _ _ (section_pullback_left h ch lv ad_cube_apply_eq_ad_apply u cn hp)
      choose H h1 h2 using fun i => exists_homogeneous_tensor_poly (ho i).1 (ho i).2
      refine ⟨∑ i, H i, .sum _ _ _ fun i _ => h1 i, fun z o => ?_⟩
      obtain ⟨p, rfl⟩ := exists_block_coordinates e' z
      rw [theta_block_diagonal_eq_prod, block_diagonal_eq_head_tail e] at *
      rw [show f _ = _ from q _ ((mem_product_domain_iff h _ _).1 o).1 _ ((mem_product_domain_iff h _ _).1 o).2, map_sum]
      simp only [← h2, theta_block_diagonal_eq_prod, Fin.prod_univ_succ]; rfl
    · rw [block_diagonal_eq_head_tail e, block_diagonal_eq_head_tail e, Fin.forall_fin_succ]
      refine .trans ⟨?_, ?_⟩ (and_congr_right fun _ => c (Fin.tail p) (Fin.tail q))
      · rintro ⟨γ, g, _, rfl, o⟩
        obtain ⟨α, s, β, t, rfl⟩ := (mem_block_group_iff h lv ad_cube_apply_eq_ad_apply γ).1 g
        rw [arithmetic_action_block_sum, pair_eq_pair_iff_1] at o
        exact ⟨⟨α, s, _, rfl, o.1⟩, β, t, _, rfl, o.2⟩
      · rintro ⟨⟨α, s, _, rfl, o⟩, β, t, _, rfl, o'⟩
        exact ⟨_, (mem_block_group_iff h lv ad_cube_apply_eq_ad_apply _).2 ⟨α, s, β, t, rfl⟩, _, rfl, by rw [arithmetic_action_block_sum, o, o']⟩
theorem vanishing_of_monomial_relations (base : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (m0 : 0 < M) {𝒯} (B : D.Base M θ 𝒯) {e : Fin j × Fin D.n ≃ Fin E.n} (h : TupleClosureAxioms e) (W) :
    fib_100.SubspaceDivisorData E M W ↔ SiegelGeometry.F.Closed_1 E.X (exists_valuation_comparison_family (exists_combined_theta_data e θ)) W := by
  obtain ⟨k, com_109, transform_polynomial_pair⟩ := B.full
  obtain ⟨a, b, c⟩ := exi_104 ch cn lv ad_cube_apply_eq_ad_apply (fun m f => (transform_polynomial_pair m f).1) j E e h
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 ad_cube_apply_eq_ad_apply
    obtain ⟨T, hT, rfl⟩ := (homogeneous_pullback_vanishing E M _ Θ 𝒮 m0 ad_cube_apply_eq_ad_apply A W).2 cl
    obtain ⟨l, -, even_coordinate_form⟩ := A.full
    have key : ∀ F ∈ T, ∃ G ∈ exists_valuation_comparison_family (exists_combined_theta_data e θ), ∀ z ∈ E.X, F z = 0 ↔ G z = 0 := fun F hF => by
      obtain ⟨i, P, hP, -, rfl⟩ := hT hF
      obtain ⟨Q, q, s⟩ := b (l * i) (fun u => eval (Θ u) (P ^ k)) (by
        rw [show k * (l * i) = l * (i * k) by ring]; exact (even_coordinate_form _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩)
      exact ⟨_, ⟨_, Q, q, fun _ => trivial, rfl⟩, fun z o => by simp only [← s z o, map_pow, pow_eq_zero_iff com_109.ne']⟩
    choose! G hG h_loc_16674 using key
    exact ⟨G '' T, by rintro _ ⟨F, a, rfl⟩; exact hG F a, Set.ext fun z => and_congr_right fun o =>
      (forall₂_congr fun F a => h_loc_16674 F a z o).trans (by simp)⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F o => ?_, rfl⟩, Set.Subset.antisymm ?_ (local_approximation_bound.subset_group_saturation _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT o
      exact polynomial_eval_mem_pullback (s := exists_combined_theta_data e θ) (fun d => analytic_on_complex_ball.P.mem_of_eq_on_domain ((analytic_on_complex_ball.P.intertwining_condition E).prod_mem (t := Finset.univ) fun i _ => a i _ (B.integral_of_derivation_valuation_bounds (d i)))
        fun _ _ => by simp [exists_combined_theta_data]) P
    · rintro _ ⟨γ, g, z, ⟨o, t⟩, rfl⟩
      have o' := local_approximation_bound.aeval_mem_valuation_subring_2 (((lv E M).1 γ).1 g).1 o
      refine ⟨o', fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      obtain ⟨p, rfl⟩ := exists_block_coordinates e z
      obtain ⟨q, w⟩ := exists_block_coordinates e (arithmeticAction_1 γ (block_diagonal_adjoint e p))
      rw [w] at o' ⊢
      obtain ⟨s, -, hs⟩ := exists_bounded_integral_realization fun i => (B.sep _ ((h.2.1 p).1 o i) _ ((h.2.1 q).1 o' i)).2
        (let ⟨δ, d, _, x, y⟩ := (c p q).1 ⟨γ, g, _, rfl, w.symm⟩ i; ⟨δ, d, x ▸ y⟩)
      have := t _ hF
      simp only [theta_block_diagonal_eq_prod] at this ⊢
      rw [hs, BoundedIntegralSolution.homogeneous_ideal_vanishes_smul hP, this, mul_zero]
theorem theta_image_and_ideal_locus (base : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (dq : SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_condition_22) (m0 : 0 < M) (C : D.LevelIndexedCoordinateFamily) {e : Fin j × Fin D.n ≃ Fin E.n} (h : TupleClosureAxioms e) :
    (∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion E.X (exists_combined_theta_data e (C.θ M)) 𝒯) ∧ SiegelGeometry.F.ideal_locus_condition (exists_combined_theta_data e (C.θ M)) SiegelGeometry.F.Alg_100 E.X ∧
    (∀ W, fib_100.SubspaceDivisorData E M W ↔ SiegelGeometry.F.Closed_1 E.X (exists_valuation_comparison_family (exists_combined_theta_data e (C.θ M))) W) ∧
    ∀ p q, block_diagonal_adjoint e q ∈ mem_of_iterate_smul_relation (E.norm_kronecker_eq_mul M) {block_diagonal_adjoint e p} ↔ ∀ i, q i ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) {p i} := by
  obtain ⟨B, z⟩ := C.base M m0 ad_cube_apply_eq_ad_apply
  obtain ⟨k, -, transform_polynomial_pair⟩ := B.full
  refine ⟨lifted_constraint_subspace B.model (π := fun (z : complex_coordinate_condition E.n ℝ) i a => z (e (i, a))) (fun z o => ?_) fun p o => ⟨_, (h.2.1 p).2 o, by simp only [block_diagonal_adjoint_apply]⟩,
    dq _ _ _ _ SiegelGeometry.F.Alg_100 ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype fun σ s x o => ?_, vanishing_of_monomial_relations ch cn lv ad_cube_apply_eq_ad_apply base homogeneous_pullback_vanishing m0 B h,
    (exi_104 ch cn lv ad_cube_apply_eq_ad_apply (fun m f => (transform_polynomial_pair m f).1) j E e h).2.2⟩
  · obtain ⟨p, rfl⟩ := exists_block_coordinates e z
    simpa only [block_diagonal_adjoint_apply] using (h.2.1 p).1 o
  · obtain ⟨p, rfl⟩ := exists_block_coordinates e x
    obtain ⟨a, b⟩ := C.ex M σ m0 ad_cube_apply_eq_ad_apply (s _ (mem_algebraicClosure_iff.2 z))
    choose q u m c using fun i => a _ ((h.2.1 p).1 o i)
    refine ⟨block_diagonal_adjoint e q, o, (h.2.1 q).2 fun i => (b _ _ _ (m i) (c i)).2.1, ?_⟩
    simp only [theta_block_diagonal_eq_prod, map_prod]
    exact exists_bounded_integral_realization (u := fun i l => σ (C.θ M (p i) l)) fun i => (b _ _ _ (m i) (c i)).2.2

end PolynomialMethods.U.ProjectivePolynomial
