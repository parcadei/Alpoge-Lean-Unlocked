import P.LinearMapMemOfSpan_M30255
import P.TendstoOfFlatValuationTransfer_M30728
import P.ExistsMonicAnnihilatorOfCommute_M12687

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.Q
open Matrix Complex finite_scale_index.RankedValueSpace finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.growth_subalgebra.binary_lie_comparison_property
section
variable {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} (σ : Std H) {V W : Submodule ℂ (complex_coordinate_condition n ℂ)} {a : complex_coordinate_condition n ℂ} {i j : Fin n}
theorem local_projective_coordinates_single (h : H.wt i = 0) : LocalProjectiveCoordinates H (Pi.single i 1 : complex_coordinate_condition n ℂ) := fun _ e =>
  Pi.single_eq_of_ne (fun c => e (by rw [c, h])) _
theorem local_projections_commute {z : complex_coordinate_condition n ℂ} (h : LocalProjectiveCoordinates H a) (k : LocalProjectiveCoordinates H z) : ad H.L ℂ a *ᵥ z = 0 := funext fun i =>
  show ∑ j, ad H.L ℂ a i j * z j = 0 from Finset.sum_eq_zero fun j _ => by_contra fun e => by
    obtain ⟨c, -, f⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((BoundedLieFiltration.ad_entry a i j).symm.trans_ne (left_ne_zero_of_mul e))
    obtain ⟨rfl, g⟩ := eq_and_weight_ne_zero_of_structure_ne_zero (by_contra fun g => left_ne_zero_of_mul f (h c g)) (Int.cast_ne_zero.1 (right_ne_zero_of_mul f))
    exact right_ne_zero_of_mul e (k _ g)
include σ
theorem exists_admissible_translate (k : Fin l) : ∃ h, LocalProjectiveCoordinates H h ∧ ad H.L ℂ h = diagonal fun a => (H.wt a k : ℂ) := by
  obtain ⟨h, e⟩ := (exists_of_even_theta_bounds σ ℂ).paired_bounds_of_parity_reduction (coefficient_commutator_identity (Pi.single k 1))
  exact ⟨h, fun i c => (exists_of_even_theta_bounds σ ℂ).ultrametric_theta_torsion_criterion (e ▸ coefficient_mem_monomial_circuit _) c, e.symm.trans (by simp [coefficient_bound_of_algebraic_independence])⟩
theorem scalar_tower_polynomial_comparison (st : ∀ h, LocalProjectiveCoordinates H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (i : Fin n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j, H.wt j ≠ H.wt i → b j = 0 := by
  suffices ∀ s : Finset (Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∃ b ∈ V, b i = c * a i ∧ ∀ j ∈ s, H.wt j ≠ H.wt i → b j = 0 from
    (this Finset.univ).imp fun _ => And.imp_right (Exists.imp fun _ h => ⟨h.1, h.2.1, fun j => h.2.2 j (Finset.mem_univ j)⟩)
  refine Finset.induction ⟨1, one_ne_zero, a, m, (one_mul _).symm, fun _ h => (Finset.notMem_empty _ h).elim⟩
    fun j s _ ⟨c, c0, b, evr_100, blm_100, def_100⟩ => ?_
  by_cases e : H.wt j = H.wt i
  · exact ⟨c, c0, b, evr_100, blm_100, (Finset.forall_mem_insert _ _ _).2 ⟨fun f => (f e).elim, def_100⟩⟩
  obtain ⟨k, e⟩ := Function.ne_iff.1 e
  obtain ⟨h, h1, h2⟩ := exists_admissible_translate σ k
  refine ⟨((H.wt i k : ℂ) - H.wt j k) * c, mul_ne_zero (sub_ne_zero.2 (Int.cast_injective.ne e.symm)) c0, _,
    sub_mem (st h h1 b evr_100) (V.smul_mem (H.wt j k : ℂ) evr_100), ?_, (Finset.forall_mem_insert _ _ _).2 ⟨fun _ => ?_, fun r p q => ?_⟩⟩ <;>
    simp only [h2, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  exacts [by rw [blm_100]; ring, sub_self _, by rw [def_100 r p q]; ring]
theorem single_mem_of_ad_stable (st : ∀ h, LocalProjectiveCoordinates H h → ∀ a ∈ V, ad H.L ℂ h *ᵥ a ∈ V) (m : a ∈ V) (e : a i ≠ 0) (w : H.wt i ≠ 0) :
    Pi.single i 1 ∈ V := by
  obtain ⟨c, c0, b, evr_100, blm_100, def_100⟩ := scalar_tower_polynomial_comparison σ st m i
  refine (V.smul_mem_iff (blm_100 ▸ mul_ne_zero c0 e : b i ≠ 0)).1 ((congrArg (· ∈ V) (funext fun j => ?_)).mp evr_100)
  obtain rfl | d := eq_or_ne j i
  · simp
  · simp [d, def_100 j fun f => d (H.one i j f.symm w).symm]
theorem algebraic_independent_of_adjoin_eq_top (co : ∀ a ∈ V, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ V) (k : ℕ) : ∀ M : Multiset (Fin n), M.card = k →
    (∀ j ∈ M, ∀ a ∈ V, ad H.L ℂ (Pi.single j 1) *ᵥ a ∈ V) → ∀ i, Pi.single i 1 ∈ V → H.wt i + (M.map H.wt).sum ≠ 0 := by
  induction k with
  | zero => intro M c _ i m; simpa [Multiset.card_eq_zero.1 c] using (co _ m i (by simp)).1
  | succ k ih =>
    intro M c st i m e
    obtain ⟨j, o⟩ := adj_100 σ i
    obtain ⟨μ, ν, r⟩ := σ.homogeneous_triple_comparison (co _ m i (by simp)).1 o
    obtain ⟨b, evr_100, blm_100⟩ : ∃ b ∈ M, H.wt b ⬝ᵥ ν < 0 := by
      by_contra! p
      have := Multiset.sum_induction (0 ≤ · ⬝ᵥ ν) (M.map H.wt) (fun a b p q => add_dotProduct a b ν ▸ add_nonneg p q)
        (by simp) (Multiset.forall_mem_map_iff.2 p)
      simp only [eq_neg_of_add_eq_zero_right e, neg_dotProduct, r.two] at this
      omega
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem evr_100
    obtain ⟨d, f⟩ := Function.ne_iff.1 (show ad H.L ℂ (Pi.single b 1) *ᵥ Pi.single i 1 ≠ 0 from fun z => by
      have := r.exists_uniform_witnesses (exists_of_even_theta_bounds σ ℂ) (mul_div_cancel₀ (μ : ℂ) two_ne_zero) (single_mem_weight_space b)
      rw [r.z (adjoint_mem_shifted_weight_space (single_mem_weight_space b) r.deriv_eq_sub_base_value) (.inl (by omega)), ad_mul_vec_eq_neg_swap _ (Pi.single b 1), z] at this
      simpa [blm_100.ne, r.ne] using congrFun this b)
    refine ih M (by simpa using c) (fun j p => st j (Multiset.mem_cons_of_mem p)) d (co _ (st b evr_100 _ m) d f).2 ?_
    rw [H.transfer_invariant_valuation_predicate b i d (by simpa [coeff_derivative_recurrence] using f), ← e, Multiset.map_cons, Multiset.sum_cons, add_comm (H.wt b), add_assoc]
theorem exists_kernel_vector_or_bounded_multiplier (exists_subst_hom_preserving_constant : ∀ a ∈ W, ∀ b ∈ W, ad H.L ℂ a *ᵥ b ∈ W) (coeff_add_2 : ∀ h, LocalProjectiveCoordinates H h → h ∈ W) (ce : ∀ z, LocalProjectiveCoordinates H z →
    (∀ a ∈ W, ∀ b ∈ W, a ⬝ᵥ scaled_mul_mem_filtration H.L ℂ *ᵥ ad H.L ℂ b *ᵥ z = 0) → ∀ a ∈ W, ad H.L ℂ z *ᵥ a = 0) :
    ∃ Λ : IntegralLieBracketBasis l, ∀ a, a ∈ W ↔ ∀ i, a i ≠ 0 → H.wt i ∈ Λ := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℂ (complex_coordinate_condition n ℂ), ∀ v, v ∈ P ↔ ∀ a ∈ W, a ⬝ᵥ scaled_mul_mem_filtration H.L ℂ *ᵥ v = 0 :=
    ⟨(toBilin' (scaled_mul_mem_filtration H.L ℂ)).orthogonal W, fun v => by
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.isOrtho_def, toBilin'_apply']⟩
  have lower_block_projection_1 : ∀ a ∈ W, ∀ v ∈ P, ad H.L ℂ a *ᵥ v ∈ P := fun a m v p => (hP _).2 fun b q => by
    rw [← neg_eq_zero, ← ad_skew_adjoint, (hP v).1 p _ (exists_subst_hom_preserving_constant a m b q)]
  have bounded_projection_weight : ∀ a ∈ W, ∀ i, a i ≠ 0 → Pi.single i 1 ∈ W := fun a m i e => (eq_or_ne (H.wt i) 0).elim
    (fun w => coeff_add_2 _ (local_projective_coordinates_single w)) (single_mem_of_ad_stable σ (fun h c => exists_subst_hom_preserving_constant h (coeff_add_2 h c)) m e)
  have kw : ∀ (R : Type) [CommRing R] i j, H.wt i + H.wt j ≠ 0 → scaled_mul_mem_filtration H.L R i j = 0 := fun R _ i j e => by
    have := dot_killing_mul_vec_eq_trace_2 (L := H.L) (R := R) (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one] at this
    exact this.trans (Finset.sum_eq_zero fun a _ => mul_mem_homogeneous_circuit (S'' := {H.wt i + H.wt j}) (ad_single_mem_homogeneous_circuit (S := {H.wt i}) rfl)
      (ad_single_mem_homogeneous_circuit (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; rfl) a a (by simpa [eq_comm] using e))
  have coordinate_field_const : ∀ a ∈ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ P := fun a m i e => by
    refine (and_iff_left_of_imp (single_mem_of_ad_stable σ (fun h c => lower_block_projection_1 h (coeff_add_2 h c)) m e)).2 fun w => ?_
    obtain ⟨c, c0, b, evr_100, blm_100, def_100⟩ := scalar_tower_polynomial_comparison σ (fun h c => lower_block_projection_1 h (coeff_add_2 h c)) m i
    refine mul_ne_zero c0 e (blm_100.symm.trans (congrFun (eq_zero_of_mulVec_eq_zero (v := b) (exists_of_even_theta_bounds σ ℂ).scaled_mul_mem_filtration.ne_zero
      (funext fun j => ?_)) i))
    exact (eq_or_ne (H.wt j) 0).elim (fun q => (single_one_dotProduct j _).symm.trans ((hP b).1 evr_100 _ (coeff_add_2 _ (local_projective_coordinates_single q))))
      fun q => show ∑ r, scaled_mul_mem_filtration H.L ℂ j r * b r = 0 from Finset.sum_eq_zero fun r _ => (eq_or_ne (H.wt r) (H.wt i)).elim (fun u => mul_eq_zero_of_left
        (kw ℂ j r (by rwa [u, w, add_zero])) _) fun u => mul_eq_zero_of_right _ (def_100 r u)
  have op : ∀ i j, H.wt i + H.wt j = 0 → Pi.single i 1 ∉ W → Pi.single j 1 ∈ P := fun i j o e => (hP _).2 fun a m => by
    rw [mulVec_single_one]
    exact Finset.sum_eq_zero fun r _ => by_contra fun u => e (H.one i r (add_right_cancel (o.trans (by_contra fun z =>
      right_ne_zero_of_mul u (kw ℂ r j (Ne.symm z))))) (fun w => e (coeff_add_2 _ (local_projective_coordinates_single w))) ▸ bounded_projection_weight a m r (left_ne_zero_of_mul u))
  have em : ∀ i, Pi.single i 1 ∈ W → Pi.single i 1 ∉ P := fun i m p => by
    obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), ∀ i, i ∈ R ↔ Pi.single i 1 ∈ W ⊓ P := ⟨Finset.univ.filter
      (Pi.single · 1 ∈ W ⊓ P), fun _ => Finset.mem_filter_univ _⟩
    have c2 : ∀ a ∈ W ⊓ P, ∀ i, a i ≠ 0 → H.wt i ≠ 0 ∧ Pi.single i 1 ∈ W ⊓ P := fun a m i e =>
      ⟨(coordinate_field_const a m.2 i e).1, bounded_projection_weight a m.1 i e, (coordinate_field_const a m.2 i e).2⟩
    have s2 : ∀ a ∈ W, ∀ v ∈ W ⊓ P, ad H.L ℂ a *ᵥ v ∈ W ⊓ P := fun a m v p => ⟨exists_subst_hom_preserving_constant a m v p.1, lower_block_projection_1 a m v p.2⟩
    obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.paired_bounds_of_standard_representation.scaled_mul_mem_filtration) fun j => ∑ r ∈ R, (H.L.c j r r : ℝ)
    have map_zeta_ratio_inv_action : ∀ u, u ⬝ᵥ scaled_mul_mem_filtration H.L ℂ *ᵥ block_mem_lie_algebra_iff z = ∑ r ∈ R, ad H.L ℂ u r r := fun u => by
      rw [show scaled_mul_mem_filtration H.L ℂ = (scaled_mul_mem_filtration H.L ℝ).map ofReal from (BoundedLieFiltration.map_scaled_matrix ofRealHom).symm, ← complexify_mul_vec_1, hz]
      simp only [BoundedLieFiltration.ad_entry, dotProduct, block_mem_lie_algebra_iff, ofReal_sum, ofReal_intCast, Finset.mul_sum]
      exact Finset.sum_comm
    have determinant_product_equations_of_fintype : LocalProjectiveCoordinates H z := fun j w => by
      have := congrFun (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 σ.paired_bounds_of_standard_representation.scaled_mul_mem_filtration) (a₁ := IsScaledOrthogonalProjection H ℝ 0 *ᵥ z) (a₂ := z) (by
        rw [mulVec_mulVec, killing_matrix_commutes_with_projection, ← mulVec_mulVec, hz]
        refine funext fun r => (mulVec_diagonal _ _ r).trans ?_
        split_ifs with q
        exacts [one_mul _, (zero_mul _).trans (Finset.sum_eq_zero fun u _ => Int.cast_eq_zero.2 (by_contra fun f =>
          q (by simpa using H.transfer_invariant_valuation_predicate _ _ _ f))).symm])) j
      rwa [IsScaledOrthogonalProjection, mulVec_diagonal, if_neg w, zero_mul, eq_comm] at this
    have unit_equation_ratio_height_le := ce (block_mem_lie_algebra_iff z) (fun j w => ofReal_eq_zero.2 (determinant_product_equations_of_fintype j w)) fun a p b q => by
      have k : ∀ a, ∀ b ∈ W, ∀ r ∈ R, (ad H.L ℂ a * ad H.L ℂ b) r r = ∑ u ∈ R, ad H.L ℂ a r u * ad H.L ℂ b u r :=
        fun a b q r o => (Finset.sum_subset R.subset_univ fun u _ f => mul_eq_zero_of_right _ (by_contra fun g =>
          f ((hR u).2 (c2 _ (s2 b q _ ((hR r).1 o)) u (by rwa [mulVec_single_one])).2))).symm
      rw [← neg_eq_zero, ← ad_skew_adjoint, map_zeta_ratio_inv_action, ad_mul_vec_eq_commutator]
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_congr rfl (k a b q), Finset.sum_congr rfl (k b a p)]
      rw [Finset.sum_comm]
      simp only [mul_comm, sub_self]
    obtain ⟨τ, e⟩ := σ.polynomial_expression_bound_map_of_monomials determinant_product_equations_of_fintype
    have four_tuple_coordinates := (map_zeta_ratio_inv_action (block_mem_lie_algebra_iff z)).trans (Finset.sum_eq_zero fun r o =>
      congrFun ((mulVec_single_one _ r).symm.trans (unit_equation_ratio_height_le _ ((hR r).1 o).1)) r)
    rw [dot_killing_mul_vec_eq_trace_2, ad_complexification, e, coefficient_bound_of_algebraic_independence, diagonal_map ofReal_zero, diagonal_mul_diagonal, trace_diagonal] at four_tuple_coordinates
    norm_cast at four_tuple_coordinates
    obtain rfl : z = 0 := σ.paired_bounds_of_standard_representation.inj (e.trans ((congrArg diagonal (funext fun a =>
      (Finset.sum_mul_self_eq_zero_iff _ _).1 four_tuple_coordinates a (Finset.mem_univ a))).trans diagonal_zero))
    refine algebraic_independent_of_adjoin_eq_top σ c2 _ (R.erase i).1 rfl (fun j o => s2 _ ((hR j).1 (Finset.mem_of_mem_erase o)).1) i ⟨m, p⟩
      ((Finset.add_sum_erase R H.wt ((hR i).2 ⟨m, p⟩)).trans (funext fun k => ?_))
    obtain ⟨h, -, f⟩ := exists_admissible_translate σ k
    have := map_zeta_ratio_inv_action h
    simp only [f, diagonal_apply_eq, show block_mem_lie_algebra_iff (0 : complex_coordinate_condition n ℝ) = 0 from rfl, mulVec_zero, dotProduct_zero] at this
    rw [Finset.sum_apply]
    exact_mod_cast this.symm
  refine ⟨.closure (H.wt '' {i | Pi.single i 1 ∈ W}), fun a => ⟨fun m i e => AddSubgroup.subset_closure ⟨i, bounded_projection_weight a m i e, rfl⟩,
    fun h => ?_⟩⟩
  rw [pi_eq_sum_univ' a]
  refine sum_mem fun i _ => (eq_or_ne (a i) 0).elim (fun e => by rw [e, zero_smul]; exact zero_mem _) fun e =>
    W.smul_mem _ (by_contra fun u => ?_)
  obtain ⟨M, m1, dot_product_singleton_words⟩ : ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧ (M.map H.wt).sum = H.wt i := by
    refine AddSubgroup.closure_induction_left (p := fun v _ => ∃ M : Multiset (Fin n), (∀ j ∈ M, Pi.single j 1 ∈ W) ∧
      (M.map H.wt).sum = v) ⟨0, by simp, rfl⟩ ?_ ?_ (h i e) <;> rintro _ ⟨j, o, rfl⟩ _ - ⟨M, m, rfl⟩
    · exact ⟨j ::ₘ M, Multiset.forall_mem_cons.2 ⟨o, m⟩, by simp⟩
    · obtain ⟨r, q⟩ := adj_100 σ j
      exact ⟨r ::ₘ M, Multiset.forall_mem_cons.2 ⟨by_contra fun f => em j o (op r j ((add_comm _ _).trans q) f), m⟩, by
        simp [eq_neg_of_add_eq_zero_right q]⟩
  obtain ⟨j, o⟩ := adj_100 σ i
  exact algebraic_independent_of_adjoin_eq_top σ coordinate_field_const _ M rfl (fun r q => lower_block_projection_1 _ (m1 r q)) j (op i j o u) (by rw [dot_product_singleton_words, add_comm, o])
end
variable {D : IsHypersurfacePresentation} {s : HomogeneousMonomialCircuit} {E : DifferentialGeneratingSystem s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {y b : complex_coordinate_condition D.n ℝ}
theorem FilteredRationalSection.is_semisimple_ad_of_commuting (h : FilteredRationalSection E S) (m : y ∈ D.X) (e : ad D.L ℝ y *ᵥ b = 0) :
    Module.End.IsSemisimple (toLin' (ad s.H.L ℂ (E *ᵥ block_mem_lie_algebra_iff b))) := by
  classical
  generalize hf : toLin' (ad s.H.L ℂ (E *ᵥ block_mem_lie_algebra_iff b)) = f
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero ((Polynomial.separable_prod_X_sub_C_iff'
    (s := (minpoly ℂ f).roots.toFinset) (f := id)).2 fun _ _ _ _ => id).squarefree (LinearMap.ext fun z => ?_)
  generalize hg : Polynomial.aeval (R := ℂ) f _ = g
  have c : ad D.L ℝ y * ad D.L ℝ b = ad D.L ℝ b * ad D.L ℝ y := sub_eq_zero.1 ((ad_mul_vec_eq_commutator y b).symm.trans (by rw [e, ad_zero_2]))
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (fib_100.ProjectivePolynomials.ad_kernel_stable (connectedComponentIn_subset _ _ m).2 (A := ad D.L ℝ b)
    (M := S * LinearMap.toMatrix' g * E) (M' := 0) (by
      linear_combination (norm := (simp only [two_smul]; noncomm_ring)) -(transpose_ad_mul_eq_neg_mul_ad (L := D.L) b * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) -
        (2 : ℝ) • (scaled_mul_mem_filtration D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c))) fun μ v q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, zero_mulVec]
    obtain o | o := eq_or_ne (E *ᵥ v) 0
    · rw [o, map_zero, mulVec_zero]
    have u : Module.End.HasEigenvector f μ (E *ᵥ v) := ⟨Module.End.mem_eigenspace_iff.2 (by
      rw [← hf, toLin'_apply, ← h.complex_linear_part_basis, ad_complexification, q, mulVec_smul]), o⟩
    rw [← hg, Module.End.aeval_apply_of_hasEigenvector u, Polynomial.eval_prod, Finset.prod_eq_zero (Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (minpoly.ne_zero_of_finite ℂ f)).2 (Module.End.isRoot_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector u)))) (by simp), zero_smul, mulVec_zero])
  simpa only [← mulVec_mulVec, h.eval_sum_smul_basis, LinearMap.toMatrix'_mulVec, zero_mulVec, mulVec_zero, LinearMap.zero_apply] using this
theorem tor (is_semisimple_ad_of_commuting : growth_subalgebra.rel_101) {z : complex_coordinate_condition s.s.N ℂ} (a : Module.End.IsSemisimple (toLin' (ad s.H.L ℂ z)))
    (c : ∀ v, ad s.H.L ℂ z *ᵥ v = 0 → ad s.H.L ℂ (annihilate_creation_prod_of_vanish s) *ᵥ v = 0) : ∃ q ∈ G s.H ⊤ (⊤ : Subring ℂ), RingBifiltration s.H s.μ q ∧
      ∀ v, LocalProjectiveCoordinates s.H (q *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := by
  obtain ⟨n, -, is_semisimple_ad_of_commuting⟩ := is_semisimple_ad_of_commuting _ _ s.H s.hH.1
  obtain ⟨-, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := is_semisimple_ad_of_commuting ⊤ ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)⟩
  obtain ⟨n, γ⟩ := auxiliary_family_mono s.hH.1
  replace γ := γ n le_rfl ℂ (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit
  obtain ⟨h, h1, h2⟩ := s2 z a
  rw [canonical_order_change_frame γ.two] at h1
  obtain ⟨-, i, i'⟩ := inv_mem_and_mul_inv s.hH.1 h1
  have hm : SurjectiveParabolicLieEndomorphism _ h := (valuation_transform_of_mem_group_1 h1).1.2
  have k : ∀ v, LocalProjectiveCoordinates s.H (h *ᵥ v) → ad s.H.L ℂ z *ᵥ v = 0 := fun v d => by
    rw [← one_mulVec (_ *ᵥ v), ← i', ← mulVec_mulVec, hm.exists_integral_commutator_expansion, local_projections_commute h2 d, mulVec_zero]
  have u := (hm.mul (weight_action_is_lie_automorphism s.μ γ.two.unit)).mul (hm.exi_104 i)
  obtain ⟨w, tez_100, twm_100⟩ := mul_vec_eq_zero_of_det_ne_zero _ (unit_image_mem s.μ trivial trivial) _ (γ.tor u (mul_reverse_mul_eq_one (mul_reverse_mul_eq_one i ((mul_le_pow_add _ _ _).trans (by
    rw [mul_inv_cancel, endomorphism_product_single]))) i') (γ.exists_base_coordinates_of_galois_stable_line u (ext_iff_mulVec.2 fun v => by
      have d := c _ (k (h⁻¹ *ᵥ IsScaledOrthogonalProjection s.H ℂ 0 *ᵥ v) (by
        rw [mulVec_mulVec, i, one_mulVec]; exact fun j e => (mulVec_diagonal _ _ j).trans (by rw [if_neg e, zero_mul])))
      rw [annihilate_creation_prod_of_vanish, ad_smul_of_comm_ring, BoundedLieFiltration.PairedRepresentationBounds.adjoint_eq_canonical_transform, smul_mulVec, smul_eq_zero_iff_right I_ne_zero] at d
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show s.H.exists_uniform_valuation_bound_of_is_algebraic s.μ γ.two.unit *ᵥ h⁻¹ *ᵥ IsScaledOrthogonalProjection s.H ℂ 0 *ᵥ v =
        h⁻¹ *ᵥ IsScaledOrthogonalProjection s.H ℂ 0 *ᵥ v from funext fun j => (mulVec_diagonal _ _ j).trans ((mul_eq_zero.1 ((mulVec_diagonal _ _ j).symm.trans
          (congrFun d j))).elim (fun e => by rw [Int.cast_eq_zero.1 e, _root_.zpow_zero, Units.val_one, one_mul])
            fun e => by rw [e, mul_zero]), mulVec_mulVec, i, one_mulVec])) fun _ => trivial) h h1 (by
    rw [mul_assoc, i', mul_one])
  obtain ⟨analytic_tensor_entry, j, j'⟩ := inv_mem_and_mul_inv s.hH.1 tez_100.1
  obtain ⟨-, ω, o, -⟩ := γ.mem_twisted_derivation_of_mem tez_100
  refine ⟨w⁻¹ * h, mul_mem analytic_tensor_entry h1, fun a b d => ?_, fun v d => k v fun a e => ?_⟩
  · have := Matrix.ext_iff.2 (show w⁻¹ * h * s.H.exists_uniform_valuation_bound_of_is_algebraic s.μ γ.two.unit = s.H.exists_uniform_valuation_bound_of_is_algebraic s.μ γ.two.unit * (w⁻¹ * h) by
      rw [← one_mul (_ * (_ * h)), ← j', mul_assoc _ w, ← mul_assoc w, twm_100, mul_assoc _ w, ← mul_assoc w, j, one_mul,
        mul_assoc _ _ h, i', mul_one, mul_assoc]) a b
    rw [multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, diagonal_mul, mul_comm, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun f => d.ne' (zpow_right_injective₀ (a := (2 : ℝ)) two_pos
      (by norm_num) (by simpa using congrArg norm f))
  · rw [← one_mul h, ← j, mul_assoc, ← mulVec_mulVec]
    exact show ∑ b, w a b * ((w⁻¹ * h) *ᵥ v) b = 0 from Finset.sum_eq_zero fun b _ => (eq_or_ne (s.H.wt b) 0).elim (fun f => mul_eq_zero_of_left
      (o a b (by rwa [f, map_zero])) _) fun f => mul_eq_zero_of_right _ (d b f)
theorem subfield_bound_of_relation_witness (is_semisimple_ad_of_commuting : growth_subalgebra.rel_101) : exists_bifiltered_root_lattice_data := fun D s E y p U t g => by
  obtain ⟨n, l, f, e, -⟩ := weighted_monomial_mem p
  have a := (g_of_lefschetz_and_symmetric_operators s).exi_106.extension_condition_of_polynomial_subspace l
  have k : ex s.H n ∈ G s.H ⊤ (⊤ : Subring ℂ) := binary_lie_comparison_property.mem_group_of_mem_valued_subfield ((mem_padic_subfield_top_iff (ν := s.μ) (exists_of_even_theta_bounds s.hH.1 ℂ)).2 ⟨a.1.2, by
    have : ad s.H.L ℂ n ∈ growth_subalgebra.HomogeneousMonomialCircuit s.H ℂ (arithmetic_function_family_of_intertwining (⊤ : IntegralLieBracketBasis s.l) s.μ 0) := ad_mem_of_support_subset fun i c => by_contra fun d => c ⟨trivial, by
      have := (l i d).1; rw [dotProduct_neg] at this; omega⟩
    rw [ex, add_assoc, add_sub_cancel_left, pow_two]
    exact add_mem this (Submodule.smul_mem _ _ (mul_mem_homogeneous_circuit this this fun v c w d => ⟨trivial, by
      rw [add_dotProduct]; exact add_pos c.2 d.2⟩))⟩)
  have f' := BoundedLieFiltration.exists_nonzero_product_inv_mem f (BoundedLieFiltration.analytic_at_det_of_entries a)
  have p₁ := zero_free_polydisc_of_bifiltration p (BoundedLieFiltration.eval_fixed_of_mem a).1 f'
  obtain ⟨m, ⟨S, h⟩, -⟩ := zero_free_polydisc_zero_iff.1 p₁
  obtain ⟨b, evr_100, blm_100, def_100⟩ := lie_word_functional_of_index_bounds g
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := tor is_semisimple_ad_of_commuting (h.is_semisimple_ad_of_commuting m blm_100) fun v c => by
    rw [← one_mulVec (annihilate_creation_prod_of_vanish s), ← nonsing_inv_mul _ (BoundedLieFiltration.analytic_at_det_of_entries a), ← mulVec_mulVec, e, mulVec_mulVec, ← h.eval_sum_smul_basis v, ← h.complex_linear_part_basis]
    exact (congrArg _ (def_100 _ (by rw [h.as, c, mulVec_zero])).2).trans (mulVec_zero _)
  have i := (inv_mem_and_mul_inv s.hH.1 bracket_quadratic_form_le).2.1
  have h' := h.algebraic_adjoin_of_dimension_gap (valuation_transform_of_mem_group_1 bracket_quadratic_form_le).1.2 i
  have c : ∀ z, LocalProjectiveCoordinates s.H z → (S * q⁻¹) *ᵥ z ∈ exists_uniform_bound_of_small_sq_integral U := fun z c => (def_100 _ (by
    rw [← mulVec_mulVec, h.as, eva_104 _ (by rwa [mulVec_mulVec, i, one_mulVec]), mulVec_zero])).1
  have p₂ := zero_free_polydisc_of_bifiltration p₁ (valuation_transform_of_mem_group_1 bracket_quadratic_form_le).1 definable_formula_exists_arrays
  rw [← Matrix.mul_assoc] at h' p₂
  refine ⟨_, mul_mem bracket_quadratic_form_le (inv_mem_and_mul_inv s.hH.1 k).1, BoundedLieFiltration.exists_leibniz_correction definable_formula_exists_arrays f', (fun (F : DifferentialGeneratingSystem s D) T (h' : FilteredRationalSection F T) (p₂ : ZeroFreePolydisc s F 0 y)
    (c : ∀ z, LocalProjectiveCoordinates s.H z → T *ᵥ z ∈ exists_uniform_bound_of_small_sq_integral U) => show ∃ Λ, root_lattice_data s U t y Λ F from ?_) _ _ h' p₂ c⟩
  have u : ∀ v ∈ exists_uniform_bound_of_small_sq_integral U, F *ᵥ v ∈ (root_coordinate_subspace U t y).map F.mulVecLin := fun v c => ⟨v, mem_root_coordinate_subspace_iff.2 (vector_mem_invariant_set g c), rfl⟩
  obtain ⟨Λ, hΛ⟩ := exists_kernel_vector_or_bounded_multiplier s.hH.1 (W := (root_coordinate_subspace U t y).map F.mulVecLin) (by
    rintro _ ⟨a, c, rfl⟩ _ ⟨b, d, rfl⟩; exact ⟨_, bracket_mem_root_coordinates g c d, h'.complex_linear_part_basis a b⟩) (fun z d => h'.eval_sum_smul_basis z ▸ u _ (c z d)) (by
      rintro z d o _ ⟨a, r, rfl⟩
      rw [mulVecLin_apply, ← h'.eval_sum_smul_basis z, ← h'.complex_linear_part_basis, bracket_eq_zero_of_centralizes g (c z d) (fun v w => eq_zero_of_pairing_vanishes_2 (lie_compatible_of_small_range g.1) (linear_map_mem_of_span (mulVecLin _) (fun x j =>
        (congrArg (· ∈ exists_uniform_bound_of_small_sq_integral U) (holds_after_finite_extension.NaturalScalarFamilyCondition.ad_mul_vec_block _ x)).mpr (root_coordinate_mem (lie_sub_of_sub g.1.2.1 _ (rational_cast_mem_real_span w) x j))) (c z d)) fun v' w' => ?_)
          (period_matrix_maps_into_subspace.1 r).1, mulVec_zero]
      rw [h'.as, ← o _ (u _ (root_coordinate_mem (rational_cast_mem_real_span w'))) _ (u _ (root_coordinate_mem (rational_cast_mem_real_span w))), dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, (ext_iff_mulVec.2 fun x => by
        rw [h'.uniform_bound_self_adjoint_integral_matrix, ← mulVec_mulVec, ← mulVec_mulVec] : ad D.L ℂ (T *ᵥ _) = T * ad s.H.L ℂ _ * F), ← Matrix.mul_assoc,
        trace_mul_comm]
      exact congrArg trace (ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, h'.complex_linear_part_basis, h'.eval_sum_smul_basis]))
  exact ⟨Λ, g, p₂, Set.ext fun z => Iff.trans (exists_congr fun _ => and_congr_left' mem_root_coordinate_subspace_iff.symm) (hΛ z)⟩

end finite_scale_index.PadicLieComparison.Q
