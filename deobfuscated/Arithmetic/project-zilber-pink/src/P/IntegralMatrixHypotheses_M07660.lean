import P.PrimeQuotientSubstitutionRelations_M47962
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra
open Matrix finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {R : Type} [CommRing R]
open binary_lie_comparison_property (Mat_100 complex_vector_locus SeparatedWeightBounds BoundedProductRing)
variable {K : Type} [Field K] {S S' S'' : Set ℤ} {h y v : complex_coordinate_condition n K}

variable (H h) in
def IntegralMatrixHypotheses (S : Set ℤ) : Submodule K (complex_coordinate_condition n K) := .span K {v | ∃ j ∈ S, ad H.L K h *ᵥ v = (j : K) • v}
theorem eval_eq_residue_of_close {j} (a : j ∈ S) (b : ad H.L K h *ᵥ v = (j : K) • v) : v ∈ IntegralMatrixHypotheses H h S := Submodule.subset_span ⟨j, a, b⟩
theorem absolute_value_comparison_of_extension_tests {W : Submodule K (complex_coordinate_condition n K)} (e : ∀ j ∈ S, ∀ v, ad H.L K h *ᵥ v = (j : K) • v → v ∈ W) : IntegralMatrixHypotheses H h S ≤ W :=
  Submodule.span_le.2 fun v ⟨j, a, b⟩ => e j a v b
theorem eval_mem_complexity_filtration_1 (e : S ⊆ S') : IntegralMatrixHypotheses H h S ≤ IntegralMatrixHypotheses H h S' := Submodule.span_mono fun _ ⟨j, a, b⟩ => ⟨j, e a, b⟩
theorem bilinear_mem_of_weight_spaces {M : Type} [AddCommGroup M] [Module K M] (f : complex_coordinate_condition n K →ₗ[K] complex_coordinate_condition n K →ₗ[K] M) {W : Submodule K M}
    (e : ∀ i ∈ S, ∀ j ∈ S', ∀ y v, ad H.L K h *ᵥ y = (i : K) • y → ad H.L K h *ᵥ v = (j : K) • v → f y v ∈ W)
    (hy : y ∈ IntegralMatrixHypotheses H h S) (wed_100 : v ∈ IntegralMatrixHypotheses H h S') : f y v ∈ W :=
  absolute_value_comparison_of_extension_tests (W := W.comap (f.flip v)) (fun i a y b => absolute_value_comparison_of_extension_tests (W := W.comap (f y)) (fun j c v d => e i a j c y v b d) wed_100) hy
theorem adjoint_action_preserves_integral_constraints (e : ∀ i ∈ S, ∀ j ∈ S', i + j ∈ S'') (hy : y ∈ IntegralMatrixHypotheses H h S) (wed_100 : v ∈ IntegralMatrixHypotheses H h S') : ad H.L K y *ᵥ v ∈ IntegralMatrixHypotheses H h S'' :=
  bilinear_mem_of_weight_spaces (mulVecBilin K K ∘ₗ matrix_to_derivation_polynomial H.L K) (fun i a j b y v c d => eval_eq_residue_of_close (e i a j b) (by
    have := congrArg (· *ᵥ v) (ad_mul_vec_eq_commutator (L := H.L) h y)
    simp only [c, ad_smul_of_comm_ring, smul_mulVec, sub_mulVec, ← mulVec_mulVec, d, mulVec_smul] at this
    show ad H.L K h *ᵥ ad H.L K y *ᵥ v = _ • ad H.L K y *ᵥ v
    rw [Int.cast_add, add_smul, this, sub_add_cancel])) hy wed_100
variable [CharZero K]
theorem pairing_eq_zero_of_integral_hypotheses (e : ∀ i ∈ S, ∀ j ∈ S', i + j ≠ 0) (hy : y ∈ IntegralMatrixHypotheses H h S) (wed_100 : v ∈ IntegralMatrixHypotheses H h S') : y ⬝ᵥ scaled_mul_mem_filtration H.L K *ᵥ v = 0 :=
  (toLinearMap₂'_apply' _ y v).symm.trans (bilinear_mem_of_weight_spaces (toLinearMap₂' K (scaled_mul_mem_filtration H.L K)) (W := ⊥) (fun i a j b y v c d => by
    have := ad_skew_adjoint (L := H.L) h y v
    rw [c, d, mulVec_smul, smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, ← Int.cast_add] at this
    exact (toLinearMap₂'_apply' _ y v).trans ((smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (e i a j b)))) hy wed_100)
theorem exists_uniform_interval_restriction : ∃ N : ℕ, ∀ S, IntegralMatrixHypotheses H h S ≤ IntegralMatrixHypotheses H h (S ∩ Set.Ioo (-N) N) := by
  obtain ⟨N, hN⟩ := (((Module.End.finite_hasEigenvalue (toLin' (ad H.L K h))).preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  refine ⟨N + 1, fun S => absolute_value_comparison_of_extension_tests fun j a v b => (em (v = 0)).elim (fun e => e ▸ zero_mem _) fun e => ?_⟩
  have := hN ⟨j, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, e⟩, rfl⟩
  exact eval_eq_residue_of_close ⟨a, by push_cast; omega, by push_cast; omega⟩ b
theorem SeparatedWeightHypotheses.aeval_zero_of_universal_vanishing (γ : SeparatedWeightHypotheses H K) (t : ∀ v, v ∈ IntegralMatrixHypotheses H h Set.univ) :
    ∃ k ∈ G H ⊤ (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K) := by
  obtain ⟨N, hN⟩ := exists_uniform_interval_restriction (H := H) (h := h)
  have lo : ∀ v, v ∈ IntegralMatrixHypotheses H h (Set.Ici (-N)) := fun v => eval_mem_complexity_filtration_1 (fun _ a => a.2.1.le) (hN _ (t v))
  have hi : ∀ j : ℤ, N ≤ j → ∀ v ∈ IntegralMatrixHypotheses H h (Set.Ici j), v = 0 := fun j a v b =>
    absolute_value_comparison_of_extension_tests (W := ⊥) (fun _ c _ _ => (c.2.2.not_ge (a.trans c.1)).elim) (hN _ b)
  have up : ∀ {z j v}, z ∈ IntegralMatrixHypotheses H h (Set.Ici 1) → v ∈ IntegralMatrixHypotheses H h (Set.Ici j) → ad H.L K z *ᵥ v ∈ IntegralMatrixHypotheses H h (Set.Ici (j + 1)) :=
    adjoint_action_preserves_integral_constraints fun i a e b => by rw [Set.mem_Ici] at *; omega
  have padic_value_prime_zpow : ∀ z ∈ IntegralMatrixHypotheses H h (Set.Ici 1), IsNilpotent (ad H.L K z) := fun z a => ⟨N + N, Matrix.ext_of_mulVec_single fun b => by
    have : ∀ m : ℕ, ad H.L K z ^ m *ᵥ Pi.single b 1 ∈ IntegralMatrixHypotheses H h (Set.Ici (-N + m)) := fun m => by
      induction m with
      | zero => simpa using lo _
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, ← add_assoc]; exact up a ih
    rw [zero_mulVec]; exact hi _ (by push_cast; omega) _ (this _)⟩
  have sp : ∀ (j : ℤ) v, ∃ p ∈ IntegralMatrixHypotheses H h (Set.Ici j), ∃ q ∈ IntegralMatrixHypotheses H h (Set.Iio j), p + q = v := fun j v => Submodule.mem_sup.1
    (absolute_value_comparison_of_extension_tests (fun i _ v b => (le_or_gt j i).elim (fun c => Submodule.mem_sup_left (eval_eq_residue_of_close (S := Set.Ici j) c b))
      fun c => Submodule.mem_sup_right (eval_eq_residue_of_close (S := Set.Iio j) c b)) (t v))
  have st : ∀ (j : ℤ), ∀ v ∈ IntegralMatrixHypotheses H h (Set.Ici j), ad H.L K h *ᵥ v - (j : K) • v ∈ IntegralMatrixHypotheses H h (Set.Ici (j + 1)) := fun j v a => by
    have := absolute_value_comparison_of_extension_tests (W := (IntegralMatrixHypotheses H h (Set.Ici (j + 1))).comap (ad H.L K h - (j : K) • 1).mulVecLin) (fun i b v c => by
      rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, c, ← sub_smul]
      exact (eq_or_lt_of_le (Set.mem_Ici.1 b)).elim (fun e => by simp [e]) fun e =>
        Submodule.smul_mem _ _ (eval_eq_residue_of_close (Set.mem_Ici.2 (Int.add_one_le_of_lt e)) c)) a
    rwa [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec] at this
  obtain ⟨h0, d, hd, c0, d1, -⟩ := γ.derivation_frame_base_change
  have r := binary_lie_comparison_property.bounded_product_of_standard (Λ := ⊤) γ.exists_uniformization_lattice
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := γ.exists_relation_of_orthogonal_containment r padic_value_prime_zpow (P := IntegralMatrixHypotheses H h (Set.Ici 0)) (fun v a => by
    obtain ⟨p, p1, q, bracket_quadratic_form_le, rfl⟩ := sp 0 v
    rwa [mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.scaled_mul_mem_filtration) (a₁ := q) (a₂ := 0) (funext fun b => by
      obtain ⟨s, s1, z, map_zeta_ratio_inv_action, e⟩ := sp 1 (Pi.single b 1)
      have := a s s1
      rw [mulVec_add, dotProduct_add, pairing_eq_zero_of_integral_hypotheses (fun i c j f => by have : 1 ≤ i := c; have : 0 ≤ j := f; omega) s1 p1, zero_add] at this
      rw [mulVec_zero, ← single_one_dotProduct b (_ *ᵥ _), ← e, add_dotProduct, this,
        pairing_eq_zero_of_integral_hypotheses (fun i c j f => by have : i < 1 := c; have : j < 0 := f; omega) map_zeta_ratio_inv_action bracket_quadratic_form_le, zero_add, Pi.zero_apply]), add_zero]) c0
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := γ.affine_relation_arithmetic_action (Λ := ⊤) (ν := 1) hd c0 (fun a f => d1 a (ne_zero_of_mem_transport f)) fun a f => mixed_anticommutator_eq_scaled_delta a fun b => f ⟨trivial, b⟩
  obtain ⟨u', -, triple_sub_one_mul_eq_zero, u4⟩ := γ.exists_right_inverse u1
  have m := (γ.padic_subfield_iff_matrix_identities.1 u1).1
  have exists_bounded_integer_kernel_generators : ∀ v, ad H.L K y *ᵥ v = 0 → u *ᵥ v ∈ integer_relation_submodule H K {0} := fun v a b c => (d1 b c).mul_right_eq_zero.1 (by
    rw [← mulVec_diagonal, ← hd, ← mem_subfield_of_algebraic_sequence, ← m.exists_integral_commutator_expansion, a, mulVec_zero, Pi.zero_apply])
  have s1 : ∀ v ∈ IntegralMatrixHypotheses H h (Set.Ici 1), (ad H.L K y).mulVecLin v ∈ IntegralMatrixHypotheses H h (Set.Ici 1) := fun v =>
    adjoint_action_preserves_integral_constraints (fun i a e b => by rw [Set.mem_Ici] at *; omega) y2
  obtain ⟨⟨z, map_zeta_ratio_inv_action⟩, determinant_product_equations_of_fintype⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L K y).mulVecLin.restrict s1)).2
    fun v a => Subtype.ext (by
      rw [← one_mulVec v.1, ← u4, ← mulVec_mulVec, γ.eq_zero_of_nilpotent_ad (exists_bounded_integer_kernel_generators v.1 (congrArg Subtype.val a)) (is_nilpotent_ad_mul_vec m triple_sub_one_mul_eq_zero (padic_value_prime_zpow _ v.2)), mulVec_zero]; rfl))
    ⟨ad H.L K y *ᵥ h, by rw [ad_mul_vec_eq_neg_swap]; simpa using st 0 y y2⟩
  have c1 := exists_bounded_integer_kernel_generators (h - z) (by rw [mulVec_sub, sub_eq_zero]; exact (congrArg Subtype.val determinant_product_equations_of_fintype).symm)
  obtain ⟨s, hs⟩ := γ.exists_uniformization_lattice.exists_ad_parameter c1
  have q : ∀ (i : ℕ) (j : ℤ), N ≤ j + i → ∀ v ∈ IntegralMatrixHypotheses H h (Set.Ici j), ∀ a, (u *ᵥ v) a ≠ 0 → ∃ e : ℤ, j ≤ e ∧ (fun k => (H.wt a k : K)) ⬝ᵥ s = e := fun i => by
    induction i with
    | zero => exact fun j a v b c e => (e (by simp [hi j (by simpa using a) v b])).elim
    | succ i ih =>
      refine fun j a v b c e => (em _).elim (fun f => ⟨j, le_rfl, f⟩) fun f =>
        (ih (j + 1) (by push_cast at a; omega) _ (sub_mem (st j v b) (up map_zeta_ratio_inv_action b)) c ?_).imp fun _ p => ⟨by omega, p.2⟩
      rw [sub_right_comm, ← sub_mulVec, ← ad_sub_1, mulVec_sub, m.exists_integral_commutator_expansion, hs, coefficient_bound_of_algebraic_independence, mulVec_smul, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 f) e
  choose b hb using γ.exists_uniformization_lattice.base.1
  choose ν _ hν using fun k => q (N + N) (-N) (by push_cast; omega) _ (lo (u' *ᵥ Pi.single (b k) 1)) (b k) (by simp [mulVec_mulVec, triple_sub_one_mul_eq_zero, -mulVec_single])
  have e : ∀ a, (fun k => (H.wt a k : K)) ⬝ᵥ s = (H.wt a ⬝ᵥ ν : ℤ) := fun a => by simp [dotProduct, ← hν, hb, Pi.single_apply]
  simp only [coefficient_bound_of_algebraic_independence, e] at hs q
  obtain ⟨w, tez_100, twm_100⟩ := γ.affine_relation_arithmetic_action (Λ := ⊤) (ν := ν) (y := u *ᵥ h) hs c1 (fun a f => (Int.cast_ne_zero.2 f.2.ne').isUnit) fun a f => by
    rw [← mulVec_sub, sub_sub_cancel]
    exact by_contra fun p => let ⟨_, p1, p2⟩ := q N 1 (by omega) z map_zeta_ratio_inv_action a p; f ⟨trivial, p1.trans_eq (Int.cast_injective p2).symm⟩
  exact ⟨_, mul_mem (mem_group_of_mem_valued_subfield tez_100) (mem_group_of_mem_valued_subfield u1), ν, by rw [← mulVec_mulVec, twm_100, hs]⟩
theorem field_module_condition_1 : valuation_growth_condition_2 := fun n l H σ => ⟨1, one_pos, fun _ K _ _ h t => by
  obtain ⟨c, -, -, hc⟩ := σ.exists_uniform_factorial_threshold
  have γ := hc c le_rfl K (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  rw [canonical_order_change_frame γ.two]
  exact γ.aeval_zero_of_universal_vanishing fun v => (iSup_le fun j v a => eval_eq_residue_of_close (Set.mem_univ j) (Module.End.mem_eigenspace_iff.1 a) : _ ≤ IntegralMatrixHypotheses H h _)
    (t.ge Submodule.mem_top)⟩

end finite_scale_index.growth_subalgebra
