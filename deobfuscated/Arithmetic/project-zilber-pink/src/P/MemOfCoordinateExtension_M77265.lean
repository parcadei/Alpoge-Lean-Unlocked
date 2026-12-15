import P.OrbitChartFamily_M34378

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]
variable [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ}
  {e : Fin r → G} {W : ℤ → Submodule ℝ G}

omit [FiniteDimensional ℝ G] in
theorem LocalProjectiveCoordinates.transfer_derivation_neg (C : LocalProjectiveCoordinates κ θ) (i : Fin r) : θ (transfer_derivation_bounds e (θ ∘ e) i) = -transfer_derivation_bounds e (θ ∘ e) i := by
  rw [transfer_derivation_bounds, map_smul, C.lie, Function.comp_apply, C.sq, ← lie_skew, smul_neg]

theorem Or.exists_fraction_of_adjoin_eq (C : LocalProjectiveCoordinates κ θ) (O : Or θ y e) (wt : ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 →
    (∀ i, ⁅transfer_derivation_bounds e (θ ∘ e) i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k) : DifferentialGeneratingSystem e (θ ∘ e) :=
  ⟨O.eval_product_coeff_relation, fun i j => (C.lie _ _).symm.trans (by rw [O.eval_product_coeff_relation, map_zero]), O.lie_generators_eq_smul, O.he,
    fun i => C.bracket_involution_eigenvector (C.transfer_derivation_neg i) (O.he i), fun i => C.bracket_eq_zero_of_fixed_by_pow (C.transfer_derivation_neg i), wt⟩

omit [FiniteDimensional ℝ G] in
theorem Or.bracket_basis_eq_indicator_smul (O : Or θ y e) (s : Finset (Fin r)) (j : Fin r) :
    ⁅DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ ∘ e) s, e j⁆ = (if j ∈ s then (2 : ℝ) else 0) • e j := by
  simpa using DifferentialGeneratingSystem.bracket_sum_eq_weight_sum_smul (fun i => O.coroot_bracket_basis i j) s

theorem Or.exi_200 (P : CentralFixedElement κ θ y p) (O : Or θ y e) (F : DifferentialGeneratingSystem e (θ ∘ e)) (s : Finset (Fin r)) :
    IndicatorDecomposition θ y (∑ i ∈ s, e i) (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ ∘ e) s) := by
  have n : θ (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ ∘ e) s) = -DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e (θ ∘ e) s := by simp [DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses, P.transfer_derivation_neg]
  refine ⟨by simpa [-map_sum, DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses] using (O.product_expansion_of_local_factors s 1 1).symm, ?_, ?_, fun c x h k => F.exi_138 h k⟩
  · rw [lie_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j h => by rw [O.bracket_basis_eq_indicator_smul, if_pos h]
  · have : y - (∑ i ∈ s, e i + θ (∑ i ∈ s, e i)) = y - ∑ j, (e j + θ (e j)) + ∑ j ∈ sᶜ, (e j + θ (e j)) := by
      rw [← Finset.sum_add_sum_compl s, map_sum, Finset.sum_add_distrib (s := s)]
      abel
    rw [this, lie_add, DifferentialGeneratingSystem.bracket_sum_eq_weight_sum_smul (m := 0) (by simpa [-lie_sub] using O.lie_residual_commutes P), lie_sum, Finset.sum_eq_zero (s := sᶜ)
      fun j h => by rw [lie_add, P.bracket_involution_eigenvector n (O.bracket_basis_eq_indicator_smul s j), O.bracket_basis_eq_indicator_smul, if_neg (Finset.mem_compl.1 h)]; simp]
    simp

theorem IndicatorDecomposition.mem_of_coordinate_extension {E w : G} (P : CentralFixedElement κ θ y p) (T : IndicatorDecomposition θ y E w) {a b c : G} (ha : a ∈ ev w 2) (hb : b ∈ ev w 2)
    (hc : c ∈ ev w 2) (x : G) : ⁅a, ⁅b, ⁅c, x⁆⁆⁆ = 0 :=
  dehomogenized_polynomial_vanishing (S := ⊤) (P := LinearMap.ker (ad a * ad b * ad c)) (P.bracket_eq_zero_of_fixed_by_pow (T.exi_106 P)) (fun _ _ => trivial) (fun m x _ n h =>
    T.exi_138 _ _ (lt_abs.2 (.inl (by linarith [(abs_le.1 (le_of_not_gt fun k => n (T.exi_138 m x k h))).1])))
      (lie_eigenvalue_add (mem_matrix_space_eval.1 ha) (lie_eigenvalue_add (mem_matrix_space_eval.1 hb) (lie_eigenvalue_add (mem_matrix_space_eval.1 hc) h)))) mem_top

theorem DifferentialGeneratingSystem.exists_auxiliary_scale {f : Fin r → G} (F : DifferentialGeneratingSystem e f) (s : Finset (Fin r)) {P : Submodule ℝ G}
    (h : ∀ (c : ℝ) (x : G), c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e f s, x⁆ = c • x → x ∈ P) : ⊤ ≤ P :=
  F.algebraic_independent_of_adjoin_eq_top (fun _ _ _ => trivial) fun m x _ n b => h _ x (by
    rcases affine_chart_of_stalk_condition (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, determinant_product_equations_of_pos, -⟩
    · simp [z]
    · rw [determinant_product_equations_of_pos]
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> split_ifs <;> norm_num) (DifferentialGeneratingSystem.bracket_sum_eq_weight_sum_smul b s)

theorem weight_space_invariant (C : LocalProjectiveCoordinates κ θ) (F : BoundedLieFiltration W) (D : Dual κ W) {H : G} {ψ : ℤ → ℝ} (h : ∀ b, ∀ x ∈ transfer_invariant_valuation_predicate W θ b, ⁅H, x⁆ = ψ b • x)
    (b : ℤ) : matrix_transform_compatible H (W b) := by
  obtain ⟨H', a1, a2, -⟩ := exists_linear_splitting C F D
  refine fun _ m => dehomogenized_polynomial_vanishing (P := (W b).comap (ad H)) (F.bracket_eq_zero_of_fixed_by_pow a2) (F.iterated_ratio_analytic_criterion (F.wei_121 a2 (lie_self _)) b) (fun c x m n k => ?_) m
  obtain ⟨c, rfl, -⟩ := F.finrank_adjoin_le_card_of_galois_labels a2 n k
  exact (congrArg (· ∈ W b) (h c x (iterated_bracket_identity C F a2 a1 k))).mpr (smul_mem _ _ m)

theorem exists_adjoint_orbit_coordinates (P : CentralFixedElement κ θ y p) (F : BoundedLieFiltration W) (D : Dual κ W) (v : G) : ∃ s ∈ W 0, ⁅y, v - s⁆ = 0 := by
  have : ⊤ ≤ W 0 ⊔ LinearMap.ker (ad y) := (top_valuation_decomposition P.toLocalProjectiveCoordinates F D).ge.trans (iSup_le fun b x h => by
    rcases le_total 0 b with k | k
    · exact mem_sup_left (F.anti k h.1)
    · exact mem_sup.2 ⟨-θ x, neg_mem (F.anti (neg_nonneg.2 k) h.2), x + θ x,
        P.exists_common_valuation_denominator _ (by rw [map_add, P.sq, add_comm]), by abel⟩)
  obtain ⟨s, a, t, b, rfl⟩ := mem_sup.1 (this (mem_top (x := v)))
  exact ⟨s, a, by rwa [add_sub_cancel_left]⟩

theorem rel (C : LocalProjectiveCoordinates κ θ) {S : Submodule ℝ G} (st : ∀ x ∈ S, θ x ∈ S) : ∃ q : G →ₗ[ℝ] G, (∀ x, q x = 0 ↔ x ∈ S) ∧
    ∀ θ, LocalProjectiveCoordinates κ θ → (∀ x ∈ S, θ x ∈ S) → ∀ x, q (θ x) = θ (q x) ∧ ApproximateQuadraticForm κ θ (q x) (q x) ≤ ApproximateQuadraticForm κ θ x x := by
  let T := ⨅ u ∈ S, LinearMap.ker (κ u)
  have affine_combination_mem_target : ∀ x, x ∈ T ↔ ∀ u ∈ S, κ u x = 0 := by simp [T]
  have h : IsCompl T S := ⟨disjoint_def.2 fun x a b => C.scalar_eq_zero_of_zero_map (by rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, ← C.iso, (affine_combination_mem_target x).1 a _ (st x b), neg_zero]),
    codisjoint_iff_le_sup.2 fun x _ => by
      obtain ⟨r, a, b⟩ := C.proj S x
      refine mem_sup.2 ⟨x - r, (affine_combination_mem_target _).2 fun u m => ?_, r, a, by abel⟩
      have := b _ (st u m)
      rwa [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, C.iso, C.sq, neg_eq_zero] at this⟩
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ : ∃ q : G →ₗ[ℝ] G, (∀ x ∈ T, q x = x) ∧ ∀ x ∈ S, q x = 0 :=
    ⟨LinearMap.ofIsCompl h T.subtype 0, fun x a => LinearMap.ofIsCompl_apply_left h ⟨x, a⟩,
      fun x a => LinearMap.ofIsCompl_apply_right h ⟨x, a⟩⟩
  refine ⟨q, fun x => ⟨fun z => ?_, definable_formula_exists_arrays x⟩, fun θ C st x => ?_⟩ <;>
    obtain ⟨t, a, s, b, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := x)))
  · rw [map_add, bracket_quadratic_form_le t a, definable_formula_exists_arrays s b, add_zero] at z
    rwa [z, zero_add]
  · have a' := (affine_combination_mem_target (θ t)).2 fun u m => by rw [← C.iso]; exact (affine_combination_mem_target t).1 a _ (st u m)
    have o : ApproximateQuadraticForm κ θ s t = 0 := neg_eq_zero.2 ((affine_combination_mem_target _).1 a' s b)
    simp [bracket_quadratic_form_le t a, definable_formula_exists_arrays s b, bracket_quadratic_form_le _ a', definable_formula_exists_arrays _ (st s b), C.approximate_quadratic_form_comm t s, o, C.dot_mul_vec_nonneg_of_mem]

theorem projective_coordinate_bound (C : LocalProjectiveCoordinates κ θ) (F : BoundedLieFiltration W) (D : Dual κ W) (fix : θ y = y) {q : G →ₗ[ℝ] G} (bracket_quadratic_form_le : ∀ x, q (θ x) = θ (q x))
    (definable_formula_exists_arrays : ∀ b, ∀ x ∈ W b, q x ∈ W b) (eva_104 : q y ∈ W 0) {ι : Type} {s : Finset ι} {b : ι → ℤ} {v : ι → G}
    (wed_100 : ∀ i, v i ∈ transfer_invariant_valuation_predicate W θ (b i)) (e : y = ∑ i ∈ s, v i) {i : ι} (m : i ∈ s) (n : b i ≠ 0)
    (u : ∀ j ∈ s, j ≠ i → b j ≠ b i) : q (v i) = 0 := by
  have g : ∀ i, q (v i) ∈ transfer_invariant_valuation_predicate W θ (b i) := fun i => ⟨definable_formula_exists_arrays _ _ (wed_100 i).1, mem_comap.2 (bracket_quadratic_form_le _ ▸ definable_formula_exists_arrays _ _ (wed_100 i).2)⟩
  have k := distinct_grades_orthogonal C F D (g i) (c := 0) ⟨eva_104, mem_comap.2 (by rwa [← bracket_quadratic_form_le, fix])⟩ n.symm
  rw [e, map_sum, map_sum, Finset.sum_eq_single_of_mem i m fun j a c => distinct_grades_orthogonal C F D (g i) (g j) (u j a c)] at k
  exact C.scalar_eq_zero_of_zero_map k

end finite_scale_index.N.A
