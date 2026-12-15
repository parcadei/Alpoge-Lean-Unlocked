import P.OperatorMulEqOfCommutators_M10720
import P.ArithmeticAction_M86749

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.MatrixSubspaces
open Matrix Finset finite_scale_index.L finite_scale_index.LT finite_scale_index.indexed_polynomial_row.R IntegralMatrix
open polynomial_differentiation_condition_1 (com_124)
variable {n : ℕ} {L : IntegralLieBracket n} {T S : Submodule ℂ (complex_coordinate_condition n ℂ)} (R : EquivariantProjection L T) {a y : complex_coordinate_condition n ℂ} {e w M : transform_compatible n ℂ}

theorem dependent_pair_germ_bound (j : Fin R.m) (y : complex_coordinate_condition n ℂ) : ∃ t : ℂ, t • R.z j = R.π j *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
theorem root_projection_commutator (h : a ∈ T) (j : Fin R.m) (y : complex_coordinate_condition n ℂ) : R.π j *ᵥ exists_integral_commutator_expansion L a y = R.α j a • R.π j *ᵥ y := by
  rw [exists_integral_commutator_expansion, ad_mul_vec_eq_sum_projections R h, mulVec_sum, sum_eq_single j (fun k _ d => ?_) (by simp)]
  · obtain ⟨t, e⟩ := dependent_pair_germ_bound R j y
    rw [← e, mulVec_smul, mulVec_smul, (R.proj_comp_smul_add j).2.1]
  · obtain ⟨t, e⟩ := dependent_pair_germ_bound R k y
    rw [← e, mulVec_smul, mulVec_smul, (R.proj_comp_smul_add k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem exists_adjoin_generator_smul_sq (j : Fin R.m) : R.α j (ad L ℂ (R.z j) *ᵥ R.z (R.polynomial_family_relation_of_det_bound j)) = 2 := ((R.co j).2.2 j).1.trans (by rw [(R.co j).2.1]; norm_num)
theorem mem_subspace_of_projections_zero (h : ∀ j, R.π j *ᵥ y = 0) : y ∈ T := by simpa [h] using (R.dec y).1
include R in
theorem mem_of_commutator_vanishes (h : ∀ s ∈ T, exists_integral_commutator_expansion L s y = 0) : y ∈ T := mem_subspace_of_projections_zero R fun j => by
  have := root_projection_commutator R (R.co j).1 j y
  rw [h _ (R.co j).1, mulVec_zero, exists_adjoin_generator_smul_sq] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero
theorem coordinate_not_mem (j : Fin R.m) : R.z j ∉ T := fun m => (R.proj_comp_smul_add j).1 ((R.proj_comp_smul_add j).2.1.symm.trans ((R.proj_comp_smul_add j).2.2.2 _ m))
theorem exists_branched_fibers_and_pullback {i : Fin R.m} (h : ∀ s ∈ T, exists_integral_commutator_expansion L s y = R.α i s • y) : y = R.π i *ᵥ y := by
  have k : ∀ j, j ≠ i → R.π j *ᵥ y = 0 := fun j d => by_contra fun z => d (R.inj _ _ fun s m => smul_left_injective ℂ z
    ((root_projection_commutator R m j y).symm.trans (by rw [h s m, mulVec_smul])))
  have := (h _ (R.co i).1).symm.trans (ad_mul_vec_eq_sum_projections R (R.co i).1 y)
  rw [sum_eq_single i (fun j _ d => by rw [k j d, smul_zero]) (by simp), exists_adjoin_generator_smul_sq] at this
  exact smul_right_injective _ two_ne_zero this
theorem exists_idempotent_of_prime_components (i : M * M = M) (c : ∀ s ∈ T, ∀ x, M *ᵥ exists_integral_commutator_expansion L s x = exists_integral_commutator_expansion L s (M *ᵥ x)) (j : Fin R.m) :
    M *ᵥ R.z j = R.z j ∨ M *ᵥ R.z j = 0 := by
  obtain ⟨t, k⟩ := dependent_pair_germ_bound R j (M *ᵥ R.z j)
  rw [← exists_branched_fibers_and_pullback R fun s m => by rw [← c s m, exists_integral_commutator_expansion, ((R.isolate_weight_component s m).2 j).1, mulVec_smul]] at k
  have := congrArg (M *ᵥ ·) k
  simp only [mulVec_smul, mulVec_mulVec, i] at this
  by_cases z : M *ᵥ R.z j = 0
  · exact Or.inr z
  · rw [smul_left_injective ℂ z (this.trans (one_smul _ _).symm), one_smul] at k
    exact Or.inl k.symm
include R in
theorem integral_submodule_of_field_condition (h : a ∈ T) (t : ⨆ i : ℤ, wt L a i = ⊤) : ∃ c, IntegralMatrixRealization L c a := by
  have k : ∀ j, ∃ k : ℤ, R.α j a = k := fun j => by_contra fun d => (R.proj_comp_smul_add j).1 ((R.proj_comp_smul_add j).2.1.symm.trans
    ((t.ge.trans (iSup_le fun i y m => (projection_zero_or_weight_eq R h m j).resolve_right fun e => d ⟨i, e⟩) :
      _ ≤ LinearMap.ker (R.π j).mulVecLin) trivial))
  choose k hk using k
  refine ⟨∑ j, (k j).natAbs, top_unique fun y _ => ?_⟩
  rw [← sub_add_cancel y (∑ j, R.π j *ᵥ y)]
  refine add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by constructor <;> omega) (fixed_or_fixed_iff_ad_eigenvalue.2 (by
    rw [(R.isolate_weight_component a h).1 _ (R.dec y).1, Int.cast_zero, zero_smul])))) (sum_mem fun j _ => Submodule.mem_iSup_of_mem (k j)
      (Submodule.mem_iSup_of_mem ?_ (fixed_or_fixed_iff_ad_eigenvalue.2 ?_)))
  · have := single_le_sum (f := fun j => (k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    constructor <;> omega
  · obtain ⟨t, e⟩ := dependent_pair_germ_bound R j y
    rw [← e, mulVec_smul, ((R.isolate_weight_component a h).2 j).1, hk, smul_comm]
theorem integral_realization_of_ad_cube (h : ad L ℂ a ^ 3 = ad L ℂ a) : IntegralMatrixRealization L 1 a := top_unique fun y _ => by
  have k : ad L ℂ a *ᵥ ad L ℂ a *ᵥ ad L ℂ a *ᵥ y = ad L ℂ a *ᵥ y := by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', h]
  have m : ∀ (i : ℤ) x, |i| ≤ 1 → ad L ℂ a *ᵥ x = (i : ℂ) • x → x ∈ ⨆ i ∈ Set.Icc (-(1 : ℕ) : ℤ) (1 : ℕ), wt L a i := fun i x p q =>
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (abs_le.1 p) (fixed_or_fixed_iff_ad_eigenvalue.2 q))
  rw [show y = (y - ad L ℂ a *ᵥ ad L ℂ a *ᵥ y) + (2 : ℂ)⁻¹ • ((ad L ℂ a *ᵥ ad L ℂ a *ᵥ y + ad L ℂ a *ᵥ y) +
    (ad L ℂ a *ᵥ ad L ℂ a *ᵥ y - ad L ℂ a *ᵥ y)) by module]
  exact add_mem (m 0 _ (by simp) (by rw [mulVec_sub, k]; simp)) (Submodule.smul_mem _ _ (add_mem
    (m 1 _ (by simp) (by rw [mulVec_add, k, add_comm, Int.cast_one, one_smul]))
    (m (-1) _ (by simp) (by rw [mulVec_sub, k, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub]))))
theorem symplectic_similitude_product_transport {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a b : complex_coordinate_condition n ℂ) : killing_pairing_ne_zero L (k.1 *ᵥ a) b = killing_pairing_ne_zero L a (k⁻¹.1 *ᵥ b) := adjoint_iff_pairing_eq.1 (by
  rw [← SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (show SurjectiveParabolicLieEndomorphism L k.1 from g.1.1) k.mul_inv, mul_assoc _ k.1, k.mul_inv, mul_one, SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (show SurjectiveParabolicLieEndomorphism L k.1 from g.1.1) k.mul_inv]) a b
theorem killing_pairing_intertwining (s : InvariantLieSubalgebra L S) (i : ∀ a, w *ᵥ w *ᵥ a = a) (o : ∀ a b, killing_pairing_ne_zero L (w *ᵥ a) b = killing_pairing_ne_zero L a (w *ᵥ b)) {f : complex_coordinate_condition n ℂ →+ complex_coordinate_condition n ℂ}
    {f' : complex_coordinate_condition n ℂ → complex_coordinate_condition n ℂ} (k : ∀ a b, killing_pairing_ne_zero L a (f' b) = 0 → killing_pairing_ne_zero L (f a) b = 0) (p : ∀ b, w *ᵥ b = b → w *ᵥ f b = f b)
    (p' : ∀ b, w *ᵥ b = b → w *ᵥ f' b = f' b) (a : complex_coordinate_condition n ℂ) : w *ᵥ f a = f (w *ᵥ a) := by
  have q : ∀ b, w *ᵥ (b + w *ᵥ b) = b + w *ᵥ b := fun b => by rw [mulVec_add, i, add_comm]
  have h1 := p _ (q a)
  have h2 : f (a - w *ᵥ a) + w *ᵥ f (a - w *ᵥ a) = 0 := s.faithful_killing_representation fun b => by
    have := k (a - w *ᵥ a) (b + w *ᵥ b) ((sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((o a _).trans (by rw [p' _ (q b)])).symm))
    rwa [killing_pairing_ne_zero, add_dotProduct, show (w *ᵥ _) ⬝ᵥ _ = _ from o _ b, ← dotProduct_add, ← mulVec_add]
  rw [map_add, mulVec_add] at h1
  rw [map_sub, mulVec_sub] at h2
  linear_combination (norm := module) (2 : ℂ)⁻¹ • (h1 + h2)
theorem completion_limit_of_lie_relations (h : AuxiliaryHypotheses L S e) (s : InvariantLieSubalgebra L S) {k : GL (Fin n) ℂ} (g : k ∈ G L ℂ) (a0 : a ≠ 0) (a1 : e *ᵥ a = a) (f : k.1 *ᵥ a = a)
    (m : ∀ x b, e *ᵥ b = b → e *ᵥ exists_integral_commutator_expansion L (k.1 *ᵥ e *ᵥ x) b = exists_integral_commutator_expansion L (k.1 *ᵥ e *ᵥ x) b) (b : complex_coordinate_condition n ℂ) :
    e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b :=
  h.min (LinearMap.eqLocus (e.mulVecLin ∘ₗ k.1.mulVecLin) k.1.mulVecLin) (fun x u b v r => by
    change e *ᵥ k.1 *ᵥ _ = k.1 *ᵥ _
    rw [h.arithmeticAction_1 s (s.sub x u) r, exists_integral_commutator_expansion, SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (show SurjectiveParabolicLieEndomorphism L k.1 from g.1.1)]
    exact m x _ v) a (by change e *ᵥ k.1 *ᵥ a = k.1 *ᵥ a; rw [f, a1]) a1 a0 b
theorem mem_span_of_kernel {m m' : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin m') (Fin n) ℚ} (h : ∀ b, A *ᵥ b = 0 → B *ᵥ b = 0)
    (k : com_124 A *ᵥ y = 0) : com_124 B *ᵥ y = 0 :=
  mul_vec_mem_of_span (W := LinearMap.ker A.mulVecLin) (V := ⊥) (fun b m => (complexify_quadratic_matrix_mul_vec B b).trans (by rw [h b m, map_zero])) y
    (mem_cell_iff_scaled_bounds.2 fun φ => funext fun i => by
      simpa [com_124, mulVec, dotProduct, map_sum, ← Rat.smul_def] using congrArg φ (congrFun k i))
theorem mem_span_complexified_matrices {D : IsHypersurfacePresentation} {ω : transform_compatible D.n ℂ} (h : ω ∈ exists_common_valuation_denominator D.L ℂ) : ω ∈ Submodule.span ℂ (com_124 '' W.matrix_sequence_congruence D) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  rw [show ω = ∑ b ∈ univ.biUnion fun p : _ × _ => (B.repr (ω p.1 p.2)).support, B b • com_124 (ω.map (B.coord b)) from ext fun i j => by
    rw [← B.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (subset_biUnion_of_mem (fun p : _ × _ => (B.repr (ω p.1 p.2)).support) (mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
    exact sum_congr rfl fun b _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun x => ext fun i j => ?_, rfl⟩)
  have := congrArg (B.coord b) (congrFun₂ (h (rational_to_complex_linear _ x)) i j)
  simp only [ad_complexification_1, mul_apply, map_apply, map_sum, ← Algebra.smul_def, mul_comm (ω _ _), map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (B.coord b _)] using this

end finite_scale_index.finitary_prime_condition.MatrixSubspaces
