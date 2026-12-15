import P.ExistsBoundedPolynomialCoefficients_M62121
import P.GradedFractionGenerators_M58596

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.BoundedMatrixComparison
open Matrix finite_scale_index.L
variable {n n' m : ℕ} {R : Type} [CommRing R] {e : Fin n ⊕ Fin n' ≃ Fin m}

variable (e R) in
def bilinear_operation_bound : (transform_compatible n R × transform_compatible n' R) →ₐ[R] transform_compatible m R := (reindexAlgEquiv R R e).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
variable (e) in
def bound_succ_of_transfer {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin m → α := Sum.elim x x' ∘ e.symm
theorem block_sum_eq_reindex_1 (p : transform_compatible n R × transform_compatible n' R) : bilinear_operation_bound R e p = reindex e e (fromBlocks p.1 0 0 p.2) := rfl
theorem block_diagonal_apply (p : transform_compatible n R × transform_compatible n' R) (a b) : bilinear_operation_bound R e p (e a) (e b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [block_sum_eq_reindex_1, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem transfer_eval_product_index (a) : bound_succ_of_transfer e x x' (e a) = Sum.elim x x' a := by simp only [bound_succ_of_transfer, Function.comp_apply, Equiv.symm_apply_apply]
variable (e) in
theorem ext_sum_coordinates {u v : Fin m → α} (h : ∀ a, u (e (.inl a)) = v (e (.inl a)))
    (h' : ∀ a, u (e (.inr a)) = v (e (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i
  exacts [h a, h' a]
theorem transfer_inl : (fun i => bound_succ_of_transfer e x x' (e (.inl i))) = x := funext fun _ => transfer_eval_product_index _ _ _
theorem transfer_inr : (fun i => bound_succ_of_transfer e x x' (e (.inr i))) = x' := funext fun _ => transfer_eval_product_index _ _ _
variable (e) in
theorem exists_split_fin_vector (u : Fin m → α) : ∃ x x', u = bound_succ_of_transfer e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), ext_sum_coordinates e (fun _ => by rw [transfer_eval_product_index]; rfl) fun _ => by rw [transfer_eval_product_index]; rfl⟩
theorem pair_eq_pair_iff_1 : bound_succ_of_transfer e x x' = bound_succ_of_transfer e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨by rw [← transfer_inl (e := e) x x', h, transfer_inl], by rw [← transfer_inr (e := e) x x', h, transfer_inr]⟩, fun h => by rw [h.1, h.2]⟩
theorem map_transfer_eq_transfer_map (f : α → β) : (fun i => f (bound_succ_of_transfer e x x' i)) = bound_succ_of_transfer e (fun i => f (x i)) fun i => f (x' i) :=
  ext_sum_coordinates e (fun _ => by simp only [transfer_eval_product_index, Sum.elim_inl]) fun _ => by simp only [transfer_eval_product_index, Sum.elim_inr]
end
variable (e R) in
def append_linear_map : (complex_coordinate_condition n R × complex_coordinate_condition n' R) →ₗ[R] complex_coordinate_condition m R where
  toFun p := bound_succ_of_transfer e p.1 p.2
  map_add' _ _ := ext_sum_coordinates e (fun _ => by simp only [Pi.add_apply, transfer_eval_product_index]; rfl) fun _ => by simp only [Pi.add_apply, transfer_eval_product_index]; rfl
  map_smul' c p := (map_transfer_eq_transfer_map p.1 p.2 (c • ·)).symm
section
variable (x y : complex_coordinate_condition n R) (x' y' : complex_coordinate_condition n' R) (p : transform_compatible n R × transform_compatible n' R)
theorem coordinate_pair_zero : bound_succ_of_transfer e (0 : complex_coordinate_condition n R) (0 : complex_coordinate_condition n' R) = 0 := (append_linear_map R e).map_zero
theorem paired_vector_add : bound_succ_of_transfer e x x' + bound_succ_of_transfer e y y' = bound_succ_of_transfer e (x + y) (x' + y') := ((append_linear_map R e).map_add (x, x') (y, y')).symm
theorem transfer_sub : bound_succ_of_transfer e x x' - bound_succ_of_transfer e y y' = bound_succ_of_transfer e (x - y) (x' - y') := ((append_linear_map R e).map_sub (x, x') (y, y')).symm
theorem smul_paired_vector (c : R) : c • bound_succ_of_transfer e x x' = bound_succ_of_transfer e (c • x) (c • x') := ((append_linear_map R e).map_smul c (x, x')).symm
theorem block_mul_vec_pair : bilinear_operation_bound R e p *ᵥ bound_succ_of_transfer e x x' = bound_succ_of_transfer e (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine ext_sum_coordinates e (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, transfer_eval_product_index, block_diagonal_apply, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem block_embedding_injective_1 : Function.Injective (bilinear_operation_bound R e) := fun _ _ h =>
  let k := fromBlocks_inj.1 ((reindex e e).injective h); Prod.ext k.1 k.2.2.2
theorem det_block_diagonal : (bilinear_operation_bound R e p).det = p.1.det * p.2.det := by rw [block_sum_eq_reindex_1, det_reindex_self, det_fromBlocks_zero₂₁]
theorem bilinear_map_base_change {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (bilinear_operation_bound R e p).map f = bilinear_operation_bound S e (p.1.map f, p.2.map f) := by
  rw [block_sum_eq_reindex_1, block_sum_eq_reindex_1, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem exists_parameter_of_commutes {g : transform_compatible m R} (h : g * bilinear_operation_bound R e (1, 0) = bilinear_operation_bound R e (1, 0) * g) : ∃ p, g = bilinear_operation_bound R e p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R e).surjective g
  have k : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R e).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at k ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at k
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← k.2.1, k.2.2.1]; rfl⟩
end
theorem block_pair_inv {A : transform_compatible n ℂ} {B : transform_compatible n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (bilinear_operation_bound ℂ e (A, B))⁻¹ = bilinear_operation_bound ℂ e (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (bilinear_operation_bound ℂ e))
theorem block_map_preserves_pairing (x : complex_coordinate_condition n ℝ) (x' : complex_coordinate_condition n' ℝ) : block_mem_lie_algebra_iff (bound_succ_of_transfer e x x') = bound_succ_of_transfer e (block_mem_lie_algebra_iff x) (block_mem_lie_algebra_iff x') := map_transfer_eq_transfer_map x x' fun t : ℝ => (t : ℂ)
theorem transfer_complexification (x : complex_coordinate_condition n ℚ) (x' : complex_coordinate_condition n' ℚ) : cartier_operator_of_perfect_field (bound_succ_of_transfer e x x') = bound_succ_of_transfer e (cartier_operator_of_perfect_field x) (cartier_operator_of_perfect_field x') := map_transfer_eq_transfer_map x x' fun t : ℚ => (t : ℝ)
theorem transfer_product_coordinates (x : complex_coordinate_condition n ℤ) (x' : complex_coordinate_condition n' ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (bound_succ_of_transfer e x x') = bound_succ_of_transfer e (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x') := map_transfer_eq_transfer_map x x' fun t : ℤ => (t : ℚ)
theorem conjugate_bilinear_iff (M : ℕ) (p q : transform_compatible n ℤ × transform_compatible n' ℤ) : ConjugatePeriodLattice M (bilinear_operation_bound ℤ e p) (bilinear_operation_bound ℤ e q) ↔ ConjugatePeriodLattice M p.1 q.1 ∧ ConjugatePeriodLattice M p.2 q.2 := by
  simp only [ConjugatePeriodLattice, ← map_sub, e.surjective.forall, block_diagonal_apply, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and, Prod.fst_sub, Prod.snd_sub]
variable (e) in
def exi_114 (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') : matrix_transformation_group m := ⟨bilinear_operation_bound ℤ e (γ.1, δ.1), bilinear_operation_bound ℤ e (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (bilinear_operation_bound ℤ e),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (bilinear_operation_bound ℤ e)⟩
theorem integral_matrix_pair_condition_2 (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') : (exi_114 e γ δ).1.map (Int.cast : ℤ → R) =
    bilinear_operation_bound R e (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := bilinear_map_base_change _ _ Int.cast_zero
theorem arithmetic_action_block_sum (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') (x : complex_coordinate_condition n ℝ) (x' : complex_coordinate_condition n' ℝ) : arithmeticAction_1 (exi_114 e γ δ) (bound_succ_of_transfer e x x') = bound_succ_of_transfer e (arithmeticAction_1 γ x) (arithmeticAction_1 δ x') := by
  rw [arithmeticAction_1, integral_matrix_pair_condition_2, block_mul_vec_pair]; rfl
theorem conjugate_period_pair_iff (M : ℕ) (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') : ConjugatePeriodLattice M (exi_114 e γ δ).1 1 ↔ ConjugatePeriodLattice M γ.1 1 ∧ ConjugatePeriodLattice M δ.1 1 := by
  rw [← map_one (bilinear_operation_bound ℤ e)]; exact conjugate_bilinear_iff M _ _
theorem one_add_norm_pair_le (x : complex_coordinate_condition n ℝ) (x' : complex_coordinate_condition n' ℝ) : 1 + ‖bound_succ_of_transfer e x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖bound_succ_of_transfer e x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rw [transfer_eval_product_index]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [transfer_eval_product_index]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem product_chart_map : Differentiable ℂ fun p : complex_coordinate_condition n ℂ × complex_coordinate_condition n' ℂ => bound_succ_of_transfer e p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (append_linear_map ℂ e)).differentiable

end finite_scale_index.fib_100.BoundedMatrixComparison
namespace finite_scale_index.fib_100.BoundedMatrixComparison
open Matrix finite_scale_index.L
open finite_scale_index.BoundedIntegralSolution (exists_bounded_polynomial_coefficients)
variable {D D' E : IsHypersurfacePresentation} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {R : Type} [CommRing R]

theorem field_realization_eq_coordinates {α : Type} (x : complex_coordinate_condition D.n α) (x' : complex_coordinate_condition D'.n α) : thi_100 e x x' = bound_succ_of_transfer e x x' := rfl
theorem block_diagonal_adjoint_eq_pair (A : transform_compatible D.n R) (B : transform_compatible D'.n R) : block_diagonal_adjoint e A B = bilinear_operation_bound R e (A, B) := rfl
variable (h : analytic_polynomial_principle e)
include h
theorem ad_paired_coordinates (x : complex_coordinate_condition D.n R) (x' : complex_coordinate_condition D'.n R) : ad E.L R (bound_succ_of_transfer e x x') = bilinear_operation_bound R e (ad D.L R x, ad D'.L R x') := h.1 R x x'
theorem ad_pair_apply (x y : complex_coordinate_condition D.n R) (x' y' : complex_coordinate_condition D'.n R) :
    ad E.L R (bound_succ_of_transfer e x x') *ᵥ bound_succ_of_transfer e y y' = bound_succ_of_transfer e (ad D.L R x *ᵥ y) (ad D'.L R x' *ᵥ y') := by rw [ad_paired_coordinates h, block_mul_vec_pair]
theorem mem_product_domain_iff (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : bound_succ_of_transfer e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X := h.2.1 x x'
theorem product_chart_basepoint : E.y₀ = bound_succ_of_transfer e D.y₀ D'.y₀ := h.2.2
theorem real_block_matrix_condition_iff (γ : matrix_transformation_group D.n) (δ : matrix_transformation_group D'.n) :
    real_matrix_condition E.L E.y₀ (exi_114 e γ δ) ↔ real_matrix_condition D.L D.y₀ γ ∧ real_matrix_condition D'.L D'.y₀ δ := by
  have k : ∀ a b, bilinear_operation_bound ℤ e (γ.1, δ.1) * ad E.L ℤ (bound_succ_of_transfer e a b) = ad E.L ℤ (bilinear_operation_bound ℤ e (γ.1, δ.1) *ᵥ bound_succ_of_transfer e a b) * bilinear_operation_bound ℤ e (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [block_mul_vec_pair, ad_paired_coordinates h, ad_paired_coordinates h, ← map_mul, ← map_mul, block_embedding_injective_1.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, bound_succ_of_transfer e a b ∈ arithmeticAction_1 (exi_114 e γ δ) '' E.X ↔ a ∈ arithmeticAction_1 γ '' D.X ∧ b ∈ arithmeticAction_1 δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, q⟩
      obtain ⟨v, w, rfl⟩ := exists_split_fin_vector e u
      rw [arithmetic_action_block_sum, pair_eq_pair_iff_1] at q
      exact ⟨⟨v, ((mem_product_domain_iff h v w).1 hu).1, q.1⟩, w, ((mem_product_domain_iff h v w).1 hu).2, q.2⟩
    · rintro ⟨⟨v, wed_100, rfl⟩, w, hw, rfl⟩
      exact ⟨bound_succ_of_transfer e v w, (mem_product_domain_iff h v w).2 ⟨wed_100, hw⟩, arithmetic_action_block_sum γ δ v w⟩
  refine ⟨fun t => ?_, fun t => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 t.2 _)).trans (mem_product_domain_iff h a b)
    have eventually_eq_of_equal_invariants := (j _ _).2 ⟨exists_bounded_polynomial_coefficients D, exists_bounded_polynomial_coefficients D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (t.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, eventually_eq_of_equal_invariants.2⟩).1, fun s => ((j a _).2 ⟨s, exists_bounded_polynomial_coefficients D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (t.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨eventually_eq_of_equal_invariants.1, s⟩).2, fun s => ((j _ b).2 ⟨exists_bounded_polynomial_coefficients D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e u
    exact (k a b).2 ⟨t.1.1 a, t.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := exists_split_fin_vector e u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 t.1.2 a) (Set.ext_iff.1 t.2.2 b))).trans (mem_product_domain_iff h a b).symm
theorem mem_block_group_iff (lv : F.CanonicalHeights_1) {M : ℕ} (h3 : 3 ∣ M) (γ : matrix_transformation_group E.n) :
    γ ∈ E.norm_kronecker_eq_mul M ↔ ∃ α ∈ D.norm_kronecker_eq_mul M, ∃ β ∈ D'.norm_kronecker_eq_mul M, γ = exi_114 e α β := by
  have k : ∀ α β, exi_114 e α β ∈ E.norm_kronecker_eq_mul M ↔ α ∈ D.norm_kronecker_eq_mul M ∧ β ∈ D'.norm_kronecker_eq_mul M := fun α β =>
    (((lv E M).1 _).trans ((and_congr (real_block_matrix_condition_iff h α β) (conjugate_period_pair_iff M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun t => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : matrix_transformation_group E.n, γ ∈ E.norm_kronecker_eq_mul M → ∃ p, γ.1 = bilinear_operation_bound ℤ e p := fun γ t => by
    obtain ⟨a, c⟩ := ((lv E M).1 γ).1 t
    refine exists_parameter_of_commutes (BoundedIntegralSolution.lie_automorphism_congruence (L := E.L) E.mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := exists_split_fin_vector e u
    simp only [block_mul_vec_pair, ad_paired_coordinates h, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, ad_zero_2, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ t
  obtain ⟨q, hq⟩ := b γ⁻¹ ((E.norm_kronecker_eq_mul M).inv_mem t)
  have e1 : p * q = 1 := block_embedding_injective_1 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := block_embedding_injective_1 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = exi_114 e ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 t).1, _, ((k _ _).1 t).2, rfl⟩
theorem product_complex_structure (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : E.complex_structure_intertwine (bound_succ_of_transfer e x x') = bilinear_operation_bound ℂ e (D.complex_structure_intertwine x, D'.complex_structure_intertwine x') :=
  (congrArg (ad E.L ℂ) (block_map_preserves_pairing x x')).trans (ad_paired_coordinates h _ _)
theorem product_projection_matrix (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : E.pm (bound_succ_of_transfer e x x') = bilinear_operation_bound ℂ e (D.pm x, D'.pm x') := by
  rw [IsHypersurfacePresentation.pm, product_complex_structure h, ← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
theorem product_coordinate_map_pair (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : E.exi_101 (bound_succ_of_transfer e x x') = bilinear_operation_bound ℂ e (D.exi_101 x, D'.exi_101 x') := by
  rw [IsHypersurfacePresentation.exi_101, product_complex_structure h, ← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
theorem paired_embedding_apply (x : complex_coordinate_condition D.n ℂ) (x' : complex_coordinate_condition D'.n ℂ) : E.e2 (bound_succ_of_transfer e x x') = bilinear_operation_bound ℂ e (D.e2 x, D'.e2 x') := by
  rw [IsHypersurfacePresentation.e2, ad_paired_coordinates h, ← map_pow, ← map_smul, ← map_one (bilinear_operation_bound ℂ e), ← map_add, ← map_add]; rfl
variable (ch : N.analytic_matrix_condition_17) {y x : complex_coordinate_condition D.n ℝ} {y' x' : complex_coordinate_condition D'.n ℝ}
include ch
theorem product_chart_coordinate_action (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    E.co (bound_succ_of_transfer e y y') (bound_succ_of_transfer e x x') = bound_succ_of_transfer e (D.co y x) (D'.co y' x') := by
  have i := block_pair_inv (e := e) (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
  rw [IsHypersurfacePresentation.co, product_projection_matrix h, product_projection_matrix h, block_map_preserves_pairing, ← map_one (bilinear_operation_bound ℂ e), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
  refine (congrArg (fun M => Complex.I • (M *ᵥ (bilinear_operation_bound ℂ e (D.pm x, D'.pm x') *ᵥ bound_succ_of_transfer e (block_mem_lie_algebra_iff y) (block_mem_lie_algebra_iff y')))) i).trans ?_
  rw [block_mul_vec_pair, block_mul_vec_pair, smul_paired_vector]; rfl
theorem product_coordinates (b : x ∈ D.X) (b' : x' ∈ D'.X) : E.co E.y₀ (bound_succ_of_transfer e x x') = bound_succ_of_transfer e (D.co D.y₀ x) (D'.co D'.y₀ x') := by
  rw [product_chart_basepoint h]; exact product_chart_coordinate_action h ch (exists_bounded_polynomial_coefficients D) b (exists_bounded_polynomial_coefficients D') b'
theorem automorphy_factor_prod_eq_mul (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : transform_compatible D.n ℂ) (g' : transform_compatible D'.n ℂ) :
    E.automorphy_factor_pow_ne_zero_and_continuous (bilinear_operation_bound ℂ e (g, g')) (bound_succ_of_transfer e x x') = D.automorphy_factor_pow_ne_zero_and_continuous g x * D'.automorphy_factor_pow_ne_zero_and_continuous g' x' := by
  rw [IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous, product_coordinates h ch b b', paired_embedding_apply h, product_chart_basepoint h, product_coordinate_map_pair h, ← map_one (bilinear_operation_bound ℂ e), ← map_sub, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, det_block_diagonal]; rfl
omit h ch
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv : matrix_function_bound := fun D D' => ⟨BoundedIntegralSolution.map_polynomial_coefficients_2 D D', BoundedIntegralSolution.eval_product_coeff_relation _ _, fun _ _ x x' => BoundedIntegralSolution.ad_paired_coordinates x x', BoundedIntegralSolution.mem_product_domain_iff, rfl⟩
theorem derivation_finset_prod (ch : N.analytic_matrix_condition_17) (lv : F.CanonicalHeights_1) : analytic_polynomial_condition_17 := fun _ _ _ e h =>
  ⟨fun _ γ h3 => (mem_block_group_iff h lv h3 γ).trans ⟨fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, congrArg Units.val k⟩,
      fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, Units.ext k⟩⟩, fun a b => ⟨exi_114 e a b, rfl⟩,
    fun _ b _ b' => ⟨product_coordinates h ch b b', automorphy_factor_prod_eq_mul h ch b b'⟩⟩

end finite_scale_index.fib_100.BoundedMatrixComparison
