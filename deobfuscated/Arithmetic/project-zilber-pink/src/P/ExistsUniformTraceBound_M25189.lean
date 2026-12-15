import P.ExistsGeometricBoundOfGenerators_M57893
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BoundedIntegralSolution
open Matrix finite_scale_index.L
variable {n n' : ℕ} {R : Type} [CommRing R]

abbrev eval_product_coeff_relation (n n' : ℕ) : Fin n ⊕ Fin n' ≃ Fin (n + n') := finSumFinEquiv
variable (R) in
def bilinear_operation_bound : (transform_compatible n R × transform_compatible n' R) →ₐ[R] transform_compatible (n + n') R := (reindexAlgEquiv R R (eval_product_coeff_relation n n')).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
def bound_succ_of_transfer {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin (n + n') → α := Sum.elim x x' ∘ (eval_product_coeff_relation n n').symm
theorem block_sum_eq_reindex_1 (p : transform_compatible n R × transform_compatible n' R) : bilinear_operation_bound R p = reindex (eval_product_coeff_relation n n') (eval_product_coeff_relation n n') (fromBlocks p.1 0 0 p.2) := rfl
theorem block_diagonal_apply (p : transform_compatible n R × transform_compatible n' R) (a b) : bilinear_operation_bound R p (eval_product_coeff_relation n n' a) (eval_product_coeff_relation n n' b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [block_sum_eq_reindex_1, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem transfer_eval_product_index (a) : bound_succ_of_transfer x x' (eval_product_coeff_relation n n' a) = Sum.elim x x' a := by simp only [bound_succ_of_transfer, Function.comp_apply, Equiv.symm_apply_apply]
theorem ext_sum_coordinates {u v : Fin (n + n') → α} (h : ∀ a, u (eval_product_coeff_relation n n' (.inl a)) = v (eval_product_coeff_relation n n' (.inl a)))
    (h' : ∀ a, u (eval_product_coeff_relation n n' (.inr a)) = v (eval_product_coeff_relation n n' (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := (eval_product_coeff_relation n n').surjective i
  exacts [h a, h' a]
theorem exists_split_fin_vector (u : Fin (n + n') → α) : ∃ x x', u = bound_succ_of_transfer x x' :=
  ⟨fun a => u (eval_product_coeff_relation n n' (.inl a)), fun a => u (eval_product_coeff_relation n n' (.inr a)), ext_sum_coordinates (fun _ => by rw [transfer_eval_product_index]; rfl) fun _ => by rw [transfer_eval_product_index]; rfl⟩
theorem pair_eq_pair_iff_1 : bound_succ_of_transfer x x' = bound_succ_of_transfer y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [transfer_eval_product_index, Sum.elim_inl] using congrFun h (eval_product_coeff_relation n n' (.inl a)),
    funext fun a => by simpa only [transfer_eval_product_index, Sum.elim_inr] using congrFun h (eval_product_coeff_relation n n' (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem map_transfer_eq_transfer_map (f : α → β) : (fun i => f (bound_succ_of_transfer x x' i)) = bound_succ_of_transfer (fun i => f (x i)) fun i => f (x' i) :=
  ext_sum_coordinates (fun _ => by simp only [transfer_eval_product_index, Sum.elim_inl]) fun _ => by simp only [transfer_eval_product_index, Sum.elim_inr]
end
variable (R) in
def append_linear_map : (complex_coordinate_condition n R × complex_coordinate_condition n' R) →ₗ[R] complex_coordinate_condition (n + n') R where
  toFun p := bound_succ_of_transfer p.1 p.2
  map_add' _ _ := ext_sum_coordinates (fun _ => by simp only [Pi.add_apply, transfer_eval_product_index]; rfl) fun _ => by simp only [Pi.add_apply, transfer_eval_product_index]; rfl
  map_smul' c p := (map_transfer_eq_transfer_map p.1 p.2 (c • ·)).symm
variable (x y : complex_coordinate_condition n R) (x' y' : complex_coordinate_condition n' R) (p : transform_compatible n R × transform_compatible n' R)
theorem coordinate_pair_zero : bound_succ_of_transfer (0 : complex_coordinate_condition n R) (0 : complex_coordinate_condition n' R) = 0 := (append_linear_map R).map_zero
theorem transfer_sub : bound_succ_of_transfer x x' - bound_succ_of_transfer y y' = bound_succ_of_transfer (x - y) (x' - y') := ((append_linear_map R).map_sub (x, x') (y, y')).symm
theorem dot_product_append : bound_succ_of_transfer x x' ⬝ᵥ bound_succ_of_transfer y y' = x ⬝ᵥ y + x' ⬝ᵥ y' := by
  simp only [dotProduct, ← (eval_product_coeff_relation n n').sum_comp, transfer_eval_product_index, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem block_mul_vec_pair : bilinear_operation_bound R p *ᵥ bound_succ_of_transfer x x' = bound_succ_of_transfer (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine ext_sum_coordinates (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← (eval_product_coeff_relation n n').sum_comp, transfer_eval_product_index, block_diagonal_apply, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem block_embedding_injective_1 : Function.Injective (bilinear_operation_bound R (n := n) (n' := n')) := fun p q h =>
  let e := fromBlocks_inj.1 ((reindex (eval_product_coeff_relation n n') (eval_product_coeff_relation n n')).injective h); Prod.ext e.1 e.2.2.2
theorem det_block_diagonal : (bilinear_operation_bound R p).det = p.1.det * p.2.det := by rw [block_sum_eq_reindex_1, det_reindex_self, det_fromBlocks_zero₂₁]
theorem trace_block_sum_1 : (bilinear_operation_bound R p).trace = p.1.trace + p.2.trace := by
  simp only [trace, diag, ← (eval_product_coeff_relation n n').sum_comp, block_diagonal_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
theorem bilinear_map_base_change {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (bilinear_operation_bound R p).map f = bilinear_operation_bound S (p.1.map f, p.2.map f) := by
  rw [block_sum_eq_reindex_1, block_sum_eq_reindex_1, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem block_product_restriction (M : Fin n → transform_compatible n R) (M' : Fin n' → transform_compatible n' R) :
    ∑ k, bound_succ_of_transfer x x' k • bound_succ_of_transfer (fun a => bilinear_operation_bound R (M a, 0)) (fun b => bilinear_operation_bound R (0, M' b)) k = bilinear_operation_bound R (∑ a, x a • M a, ∑ b, x' b • M' b) := by
  simp only [← (eval_product_coeff_relation n n').sum_comp, transfer_eval_product_index, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← map_smul, ← map_sum, ← map_add]
  exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem block_sum_right_column (j) : (fun k => bilinear_operation_bound R p k (eval_product_coeff_relation n n' j)) =
    bound_succ_of_transfer (fun a => fromBlocks p.1 0 0 p.2 (.inl a) j) fun b => fromBlocks p.1 0 0 p.2 (.inr b) j :=
  ext_sum_coordinates (fun _ => by rw [block_diagonal_apply, transfer_eval_product_index]; rfl) fun _ => by rw [block_diagonal_apply, transfer_eval_product_index]; rfl
theorem exists_parameter_of_commutes {g : transform_compatible (n + n') R} (h : g * bilinear_operation_bound R (1, 0) = bilinear_operation_bound R (1, 0) * g) : ∃ p, g = bilinear_operation_bound R p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R (eval_product_coeff_relation n n')).surjective g
  have e : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R (eval_product_coeff_relation n n')).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at e ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at e
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← e.2.1, e.2.2.1]; rfl⟩
theorem block_sum_pos_def (p : transform_compatible n ℝ × transform_compatible n' ℝ) : (bilinear_operation_bound ℝ p).PosDef ↔ p.1.PosDef ∧ p.2.PosDef := by
  have t : (bilinear_operation_bound ℝ p)ᴴ = bilinear_operation_bound ℝ (p.1ᴴ, p.2ᴴ) := by
    rw [block_sum_eq_reindex_1, block_sum_eq_reindex_1, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  simp only [posDef_iff_dotProduct_mulVec, IsHermitian, t, block_embedding_injective_1.eq_iff, Prod.ext_iff, star_trivial]
  refine ⟨fun h => ⟨⟨h.1.1, fun v e => ?_⟩, h.1.2, fun v e => ?_⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun u e => ?_⟩⟩
  · simpa [block_mul_vec_pair, dot_product_append] using h.2 (x := bound_succ_of_transfer v 0) fun z => e ((pair_eq_pair_iff_1 _ _ _ _).1 (z.trans coordinate_pair_zero.symm)).1
  · simpa [block_mul_vec_pair, dot_product_append] using h.2 (x := bound_succ_of_transfer 0 v) fun z => e ((pair_eq_pair_iff_1 _ _ _ _).1 (z.trans coordinate_pair_zero.symm)).2
  · obtain ⟨v, w, rfl⟩ := exists_split_fin_vector u
    rw [block_mul_vec_pair, dot_product_append]
    by_cases a : v = 0
    · rw [a, zero_dotProduct, zero_add]; exact h.2.2 fun b => e (by rw [a, b, coordinate_pair_zero])
    by_cases b : w = 0
    · rw [b, zero_dotProduct, add_zero]; exact h.1.2 a
    exact add_pos (h.1.2 a) (h.2.2 b)

def local_property_of_uniform_presentations (L : IntegralLieBracket n) (L' : IntegralLieBracket n') : IntegralLieBracket (n + n') where
  c := bound_succ_of_transfer (fun a => bilinear_operation_bound ℤ (L.c a, 0)) fun b => bilinear_operation_bound ℤ (0, L'.c b)
  alt i j k := by
    obtain ⟨i, rfl⟩ := (eval_product_coeff_relation n n').surjective i
    obtain ⟨j, rfl⟩ := (eval_product_coeff_relation n n').surjective j
    obtain ⟨k, rfl⟩ := (eval_product_coeff_relation n n').surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [transfer_eval_product_index, Sum.elim_inl, Sum.elim_inr, block_diagonal_apply] <;> first | exact L.alt i j k | exact L'.alt i j k | rfl
  jac i j := by
    obtain ⟨i, rfl⟩ := (eval_product_coeff_relation n n').surjective i
    obtain ⟨j, rfl⟩ := (eval_product_coeff_relation n n').surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [transfer_eval_product_index, Sum.elim_inl, Sum.elim_inr, fun p j k => congrFun (block_sum_right_column (R := ℤ) (n := n) (n' := n') p j) k, block_product_restriction,
        ← map_mul, ← map_sub] <;> exact congrArg _ (Prod.ext (by simp [L.jac]) (by simp [L'.jac]))
variable {L : IntegralLieBracket n} {L' : IntegralLieBracket n'}
theorem ad_paired_coordinates : ad (local_property_of_uniform_presentations L L') R (bound_succ_of_transfer x x') = bilinear_operation_bound R (ad L R x, ad L' R x') := by
  rw [ad, ad, ad, ← block_product_restriction]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ((congrFun (map_transfer_eq_transfer_map _ _ fun A : transform_compatible (n + n') ℤ => A.map (Int.cast : ℤ → R)) k).trans ?_)
  simp only [bilinear_map_base_change _ _ (Int.cast_zero (R := R)), Matrix.map_zero _ (Int.cast_zero (R := R))]
theorem form_direct_sum : scaled_mul_mem_filtration (local_property_of_uniform_presentations L L') R = bilinear_operation_bound R (scaled_mul_mem_filtration L R, scaled_mul_mem_filtration L' R) := exists_endomorphism_of_transcendence_basis fun u v => by
  obtain ⟨a, a', rfl⟩ := exists_split_fin_vector u
  obtain ⟨b, b', rfl⟩ := exists_split_fin_vector v
  rw [dot_killing_mul_vec_eq_trace_2, block_mul_vec_pair, dot_product_append, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, ad_paired_coordinates, ad_paired_coordinates, ← map_mul, trace_block_sum_1]
  rfl
theorem homogeneous_system_membership_pair (x : complex_coordinate_condition n ℝ) (x' : complex_coordinate_condition n' ℝ) : bound_succ_of_transfer x x' ∈ homogeneous_system_of_integral_extension (local_property_of_uniform_presentations L L') ↔ x ∈ homogeneous_system_of_integral_extension L ∧ x' ∈ homogeneous_system_of_integral_extension L' := by
  simp only [homogeneous_system_of_integral_extension, Set.mem_ofPred_eq]
  rw [ad_paired_coordinates, form_direct_sum, ← map_one (bilinear_operation_bound ℝ), ← map_pow, ← map_pow, ← map_smul, ← map_add, ← map_mul, ← map_neg, ← map_neg,
    block_embedding_injective_1.eq_iff, block_sum_pos_def, Prod.ext_iff]
  exact and_and_and_comm

def map_polynomial_coefficients_2 (D D' : IsHypersurfacePresentation) : IsHypersurfacePresentation := ⟨D.n + D'.n, local_property_of_uniform_presentations D.L D'.L, bound_succ_of_transfer D.y₀ D'.y₀, (homogeneous_system_membership_pair _ _).2 ⟨D.mem, D'.mem⟩⟩
variable {D D' : IsHypersurfacePresentation}
theorem mem_product_domain_iff (x : complex_coordinate_condition D.n ℝ) (x' : complex_coordinate_condition D'.n ℝ) : bound_succ_of_transfer x x' ∈ (map_polynomial_coefficients_2 D D').X ↔ x ∈ D.X ∧ x' ∈ D'.X := by
  have m := fun D : IsHypersurfacePresentation => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have c := fun D : IsHypersurfacePresentation => (isPreconnected_connectedComponentIn : IsPreconnected D.X)
  have k : ∀ (F : IsHypersurfacePresentation) (f : Fin F.n → Fin D.n ⊕ Fin D'.n), Sum.elim D.y₀ D'.y₀ ∘ f = F.y₀ →
      (∀ a ∈ homogeneous_system_of_integral_extension D.L, ∀ b ∈ homogeneous_system_of_integral_extension D'.L, Sum.elim a b ∘ f ∈ homogeneous_system_of_integral_extension F.L) → bound_succ_of_transfer x x' ∈ (map_polynomial_coefficients_2 D D').X → Sum.elim x x' ∘ f ∈ F.X :=
    fun F f e s h => ((c (map_polynomial_coefficients_2 D D')).image (fun u : complex_coordinate_condition (D.n + D'.n) ℝ => fun a => u (eval_product_coeff_relation _ _ (f a)))
      (continuous_pi fun a => continuous_apply _).continuousOn).subset_connectedComponentIn
      ⟨_, m _, (funext fun a => transfer_eval_product_index _ _ (f a)).trans e⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨a, b, rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D'.n) u
        have := (homogeneous_system_membership_pair a b).1 (local_approximation_bound.mem_homogeneous_system hu)
        simp only [transfer_eval_product_index]
        exact s a this.1 b this.2) ⟨_, h, funext fun a => transfer_eval_product_index _ _ (f a)⟩
  refine ⟨fun h => ⟨k D .inl rfl (fun _ a _ _ => a) h, k D' .inr rfl (fun _ _ _ b => b) h⟩, fun h => ?_⟩
  exact (((c D).prod (c D')).image (append_linear_map ℝ) (append_linear_map ℝ).continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn
    ⟨(D.y₀, D'.y₀), ⟨m D, m D'⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (homogeneous_system_membership_pair _ _).2 ⟨local_approximation_bound.mem_homogeneous_system hu.1, local_approximation_bound.mem_homogeneous_system hu.2⟩) ⟨(x, x'), h, rfl⟩
theorem exists_block_ad_equiv (D D' : IsHypersurfacePresentation) : ∃ (E : IsHypersurfacePresentation) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
    (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
      reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
    ∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X :=
  ⟨map_polynomial_coefficients_2 D D', eval_product_coeff_relation _ _, fun _ _ x x' => ad_paired_coordinates x x', mem_product_domain_iff⟩

def exi_114 (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') : matrix_transformation_group (n + n') := ⟨bilinear_operation_bound ℤ (γ.1, δ.1), bilinear_operation_bound ℤ (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (bilinear_operation_bound ℤ),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (bilinear_operation_bound ℤ)⟩
theorem integral_matrix_pair_condition_2 (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') : (exi_114 γ δ).1.map (Int.cast : ℤ → R) =
    bilinear_operation_bound R (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := bilinear_map_base_change _ _ Int.cast_zero
theorem arithmetic_action_block_sum (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') (x : complex_coordinate_condition n ℝ) (x' : complex_coordinate_condition n' ℝ) : arithmeticAction_1 (exi_114 γ δ) (bound_succ_of_transfer x x') = bound_succ_of_transfer (arithmeticAction_1 γ x) (arithmeticAction_1 δ x') := by
  rw [arithmeticAction_1, integral_matrix_pair_condition_2, block_mul_vec_pair]; rfl
theorem conjugate_period_pair_iff (M : ℕ) (γ : matrix_transformation_group n) (δ : matrix_transformation_group n') : ConjugatePeriodLattice M (exi_114 γ δ).1 1 ↔ ConjugatePeriodLattice M γ.1 1 ∧ ConjugatePeriodLattice M δ.1 1 := by
  have e : (exi_114 γ δ).1 - 1 = bilinear_operation_bound ℤ (γ.1 - 1, δ.1 - 1) := by
    rw [← map_one (bilinear_operation_bound ℤ)]; exact (map_sub (bilinear_operation_bound ℤ) (γ.1, δ.1) 1).symm
  simp only [ConjugatePeriodLattice, e, (eval_product_coeff_relation n n').surjective.forall, block_diagonal_apply, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and]
theorem real_block_matrix_condition_iff (γ : matrix_transformation_group D.n) (δ : matrix_transformation_group D'.n) :
    real_matrix_condition (map_polynomial_coefficients_2 D D').L (map_polynomial_coefficients_2 D D').y₀ (exi_114 γ δ) ↔ real_matrix_condition D.L D.y₀ γ ∧ real_matrix_condition D'.L D'.y₀ δ := by
  have m := fun D : IsHypersurfacePresentation => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have k : ∀ a b, bilinear_operation_bound ℤ (γ.1, δ.1) * ad (local_property_of_uniform_presentations D.L D'.L) ℤ (bound_succ_of_transfer a b) = ad (local_property_of_uniform_presentations D.L D'.L) ℤ (bilinear_operation_bound ℤ (γ.1, δ.1) *ᵥ bound_succ_of_transfer a b) * bilinear_operation_bound ℤ (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [block_mul_vec_pair, ad_paired_coordinates, ad_paired_coordinates, ← map_mul, ← map_mul, block_embedding_injective_1.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, bound_succ_of_transfer a b ∈ arithmeticAction_1 (exi_114 γ δ) '' (map_polynomial_coefficients_2 D D').X ↔ a ∈ arithmeticAction_1 γ '' D.X ∧ b ∈ arithmeticAction_1 δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨v, w, rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D'.n) u
      rw [arithmetic_action_block_sum, pair_eq_pair_iff_1] at e
      exact ⟨⟨v, ((mem_product_domain_iff v w).1 hu).1, e.1⟩, w, ((mem_product_domain_iff v w).1 hu).2, e.2⟩
    · rintro ⟨⟨v, wed_100, rfl⟩, w, hw, rfl⟩
      exact ⟨bound_succ_of_transfer v w, (mem_product_domain_iff v w).2 ⟨wed_100, hw⟩, arithmetic_action_block_sum γ δ v w⟩
  refine ⟨fun h => ?_, fun h => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 h.2 _)).trans (mem_product_domain_iff a b)
    have eventually_eq_of_equal_invariants := (j _ _).2 ⟨m D, m D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (h.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, eventually_eq_of_equal_invariants.2⟩).1, fun s => ((j a _).2 ⟨s, m D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (h.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨eventually_eq_of_equal_invariants.1, s⟩).2, fun s => ((j _ b).2 ⟨m D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D'.n) u
    exact (k a b).2 ⟨h.1.1 a, h.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := exists_split_fin_vector (n := D.n) (n' := D'.n) u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 h.1.2 a) (Set.ext_iff.1 h.2.2 b))).trans (mem_product_domain_iff a b).symm
theorem lie_automorphism_congruence {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {ε g g' : transform_compatible n ℤ} (id : ε * ε = ε)
    (hε : ∀ x, ad L ℤ (ε *ᵥ x) = ε * ad L ℤ x ∧ ad L ℤ (ε *ᵥ x) = ad L ℤ x * ε) (hg : SurjectiveParabolicLieEndomorphism L g) (e : g * g' = 1) (c : ConjugatePeriodLattice 3 g 1) :
    g * ε = ε * g := by
  have e' := mul_eq_one_comm.1 e
  have inj : ∀ u v, ad L ℤ u = ad L ℤ v → u = v := fun u v h => by
    have k : ∀ u, ad L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u) = (ad L ℤ u).map (Int.cast : ℤ → ℚ) := fun u => by
      ext i j; simp only [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
    exact funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective_1 blo_104 (a₁ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero u) (a₂ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v) (by rw [k, k, h])) i)
  have h1 : ∀ x, ad L ℤ ((g * ε * g') *ᵥ x) = ad L ℤ x * (g * ε * g') := fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg.adjoint_matrix_eq e, (hε _).2, (hg.exi_104 e).adjoint_matrix_eq e']
    simp only [← mul_assoc, e, one_mul]
  have id' : g * ε * g' * (g * ε * g') = g * ε * g' := by
    rw [mul_assoc (g * ε), ← mul_assoc g', ← mul_assoc g', e', one_mul, ← mul_assoc, mul_assoc g, id]
  choose a ha using c
  have eg : g = 1 + (3 : ℤ) • Matrix.of a := sub_eq_iff_eq_add'.1 (Matrix.ext ha)
  have d3 : g * ε * g' - ε = (3 : ℤ) • ((Matrix.of a * ε - ε * Matrix.of a) * g') := by
    rw [← smul_mul_assoc, show (3 : ℤ) • (Matrix.of a * ε - ε * Matrix.of a) = g * ε - ε * g by rw [eg]; noncomm_ring,
      sub_mul, mul_assoc ε, e, mul_one]
  suffices z : g * ε * g' - ε = 0 by rw [← congrArg (· * g) (sub_eq_zero.1 z), mul_assoc, e', mul_one]
  generalize g * ε * g' = η at h1 id' d3
  have cm : ε * η = η * ε := ext_of_mulVec_single fun i => inj _ _ (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, (hε _).1, h1, h1, (hε _).1, mul_assoc])
  have mem_of_coordinate_extension : (η - ε) * (η - ε) * (η - ε) = η - ε := by
    have u : η * ε * η = η * ε := by rw [mul_assoc, cm, ← mul_assoc, id']
    have v : η * ε * ε = η * ε := by rw [mul_assoc, id]
    simp only [mul_sub, sub_mul, id, id', cm, u, v]
    abel
  generalize η - ε = d at d3 mem_of_coordinate_extension
  generalize (Matrix.of a * ε - ε * Matrix.of a) * g' = A at d3
  have exists_monic_division_degree_bound : ∀ k : ℕ, ∃ B, d = (3 : ℤ) ^ k • B := fun k => by
    induction k with
    | zero => exact ⟨d, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B * A * d, by rw [← smul_mul_assoc, pow_succ, ← smul_mul_smul_comm, ← hB, ← d3, mem_of_coordinate_extension]⟩
  ext i j
  obtain ⟨B, hB⟩ := exists_monic_division_degree_bound (d i j).natAbs
  refine Int.eq_zero_of_abs_lt_dvd ⟨B i j, congrFun (congrFun hB i) j⟩ ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self (by norm_num)
theorem mem_block_group_iff (lv : F.CanonicalHeights_1) {M : ℕ} (h3 : 3 ∣ M) (γ : matrix_transformation_group (D.n + D'.n)) :
    γ ∈ (map_polynomial_coefficients_2 D D').norm_kronecker_eq_mul M ↔ ∃ α ∈ D.norm_kronecker_eq_mul M, ∃ β ∈ D'.norm_kronecker_eq_mul M, γ = exi_114 α β := by
  have k : ∀ α β, exi_114 α β ∈ (map_polynomial_coefficients_2 D D').norm_kronecker_eq_mul M ↔ α ∈ D.norm_kronecker_eq_mul M ∧ β ∈ D'.norm_kronecker_eq_mul M := fun α β =>
    (((lv (map_polynomial_coefficients_2 D D') M).1 _).trans ((and_congr (real_block_matrix_condition_iff α β) (conjugate_period_pair_iff M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun h => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : matrix_transformation_group (D.n + D'.n), γ ∈ (map_polynomial_coefficients_2 D D').norm_kronecker_eq_mul M → ∃ p, γ.1 = bilinear_operation_bound ℤ p := fun γ h => by
    obtain ⟨a, c⟩ := ((lv (map_polynomial_coefficients_2 D D') M).1 γ).1 h
    refine exists_parameter_of_commutes (lie_automorphism_congruence (L := local_property_of_uniform_presentations D.L D'.L) (map_polynomial_coefficients_2 D D').mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := exists_split_fin_vector u
    simp only [block_mul_vec_pair, ad_paired_coordinates, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, ad_zero_2, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ h
  obtain ⟨q, hq⟩ := b γ⁻¹ (((map_polynomial_coefficients_2 D D').norm_kronecker_eq_mul M).inv_mem h)
  have e1 : p * q = 1 := block_embedding_injective_1 (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := block_embedding_injective_1 (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = exi_114 ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 h).1, _, ((k _ _).1 h).2, rfl⟩

end finite_scale_index.BoundedIntegralSolution
