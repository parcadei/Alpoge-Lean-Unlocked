import P.MatrixReductionOfAuxiliaryBounds_M17392

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Complex Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT
open polynomial_differentiation_condition_1 (com_124)

section
variable {l m n B B' : ℕ} {ψ ψ' : InvolutionPreservingRepresentation m n ℂ}
def representation_bound (B : ℕ) (ψ : InvolutionPreservingRepresentation m n ℂ) : Prop := ∃ N, 0 < N ∧ N ≤ B ∧ ∀ i j, IsIntegral ℤ (N * ψ i j)
theorem is_integral_int_cast_complex (z : ℤ) : IsIntegral ℤ (z : ℂ) := isIntegral_algebraMap
theorem representation_bound.le (h : representation_bound B ψ) (k : B ≤ B') : representation_bound B' ψ := h.imp fun _ u => ⟨u.1, u.2.1.trans k, u.2.2⟩
theorem representation_bound.trdeg_of_independent_coordinate_polynomials (h : representation_bound B ψ) : representation_bound B ψᵀ := h.imp fun _ u => ⟨u.1, u.2.1, fun i j => u.2.2 j i⟩
theorem representation_bound.mul {χ : InvolutionPreservingRepresentation n l ℂ} : representation_bound B ψ → representation_bound B' χ → representation_bound (B * B') (ψ * χ) := fun ⟨N, a, b, c⟩ ⟨N', a', b', c'⟩ =>
  ⟨N * N', Nat.mul_pos a a', Nat.mul_le_mul b b', fun i j => by
    rw [mul_apply, Finset.mul_sum]
    exact IsIntegral.sum _ fun k _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (c i k).mul (c' k j)⟩
theorem representation_bound_int_cast (A : InvolutionPreservingRepresentation m n ℤ) : representation_bound 1 (A.map Int.cast) := ⟨1, one_pos, le_rfl, fun i j => by simpa using is_integral_int_cast_complex (A i j)⟩
theorem representation_bound_zero : representation_bound 1 (0 : InvolutionPreservingRepresentation m n ℂ) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegral_zero⟩
theorem representation_bound_sum {κ : Type} {s : Finset κ} {f : κ → InvolutionPreservingRepresentation m n ℂ} (h : ∀ i ∈ s, representation_bound B (f i)) (b : 0 < B) (c : s.card ≤ l) :
    representation_bound (B ^ l) (∑ i ∈ s, f i) := by
  choose! N a1 a2 a3 using h
  refine ⟨∏ i ∈ s, N i, Finset.prod_pos a1, (Finset.prod_le_pow_card _ _ _ a2).trans (Nat.pow_le_pow_right b c), fun i j => ?_⟩
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k u => (Finset.dvd_prod_of_mem N u).elim fun c e => ?_
  rw [e, Nat.cast_mul, mul_right_comm]
  exact (a3 k u i j).mul (is_integral_int_cast_complex c)
theorem exists_representation_bound (A : InvolutionPreservingRepresentation m n ℚ) : ∃ B, representation_bound B (com_124 A) := by
  obtain ⟨d, Z, -, p, e, -⟩ := exists_common_positive_denominator A A
  exact ⟨d, d, p, le_rfl, fun i j => (show ((Z i j : ℤ) : ℂ) = d * (A i j : ℂ) by
    exact_mod_cast (show ((Z i j : ℤ) : ℚ) = d * A i j from congrFun₂ e i j)) ▸ is_integral_int_cast_complex _⟩
theorem representation_bound.hol_100 (h : representation_bound B ψ') {a b : ℕ} (p : 0 < a) (e : (a : ℂ) • ψ = (b : ℂ) • ψ') : representation_bound (B * a) ψ := h.elim fun N u =>
  ⟨N * a, Nat.mul_pos u.1 p, Nat.mul_le_mul_right a u.2.1, fun i j => by
    rw [Nat.cast_mul, mul_assoc, show a * ψ i j = b * ψ' i j from congrFun₂ e i j, mul_left_comm]
    exact (is_integral_int_cast_complex b).mul (u.2.2 i j)⟩
end

variable {n n' : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket n'} {S : Submodule ℂ (complex_coordinate_condition n ℂ)} {S' : Submodule ℂ (complex_coordinate_condition n' ℂ)} {P : transform_compatible n ℂ}
  {e : transform_compatible n' ℂ} {A : InvolutionPreservingRepresentation n' n ℂ}
theorem aeval_eq_zero_iff_of_split (M : transform_compatible n ℂ) (z : ℂ) : z ∈ M.charpoly.roots ↔ ∃ v ≠ 0, M *ᵥ v = z • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, diagonal_const_mulVec, sub_eq_zero, eq_comm]
theorem elliptic_relation_descent (M : transform_compatible n ℂ) : M.charpoly.roots.card ≤ n :=
  (Polynomial.card_roots' _).trans_eq (M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))
theorem with_top_add_lt_add_of_lt_of_le {x a b v : M.G L} (t : IsSl2Triple x a b) {k : ℤ} (d : v ≠ 0) (u : ⁅x, v⁆ = (k : ℂ) • v) : k < 2 * n := by
  classical
  refine lt_of_not_ge fun w => Nat.not_succ_le_self n ((Finset.card_range _).ge.trans ((Finset.card_le_card_of_injOn
    (fun i : ℕ => ((k - 2 * i : ℤ) : ℂ)) (fun i m => Multiset.mem_toFinset.2 ((aeval_eq_zero_iff_of_split (ad L ℂ x) _).2 ?_)) fun i _ j _ e => by
      have := Int.cast_injective e; omega).trans ((Multiset.toFinset_card_le _).trans (elliptic_relation_descent _))))
  replace m : i < n + 1 := Finset.mem_range.1 m
  induction i with
  | zero => exact ⟨v, d, u.trans (congrArg (· • v) (by simp))⟩
  | succ i ih =>
    obtain ⟨y, frame_residual, mixed_anticommutator_eq_scaled_delta⟩ : ∃ y : M.G L, y ≠ 0 ∧ ⁅x, y⁆ = ((k - 2 * i : ℤ) : ℂ) • y := ih (by omega)
    refine ⟨(⁅b, y⁆ : M.G L), fun z => ?_, show ⁅x, ⁅b, y⁆⁆ = ((k - 2 * (i + 1 : ℕ) : ℤ) : ℂ) • ⁅b, y⁆ from ?_⟩
    · obtain ⟨c, h⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -((k - 2 * i : ℤ) : ℂ))
        ⟨frame_residual, by rw [neg_lie, mixed_anticommutator_eq_scaled_delta, neg_smul], z⟩
      have : -(k - 2 * i) = (c : ℤ) := by exact_mod_cast h
      omega
    · rw [leibniz_lie, t.lie_lie_smul_f ℂ, mixed_anticommutator_eq_scaled_delta, neg_lie, smul_lie, lie_smul, ← neg_smul, ← add_smul]
      exact congrArg (· • _) (by push_cast; ring)
theorem exi_200 {x a b : complex_coordinate_condition n ℂ} (d : a ≠ 0) (h1 : exists_integral_commutator_expansion L a b = x) (h2 : exists_integral_commutator_expansion L x a = a + a) (h3 : exists_integral_commutator_expansion L x b = -(b + b)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ killing_pairing_ne_zero L x x = m := by
  have t : IsSl2Triple (L := M.G L) x a b := ⟨fun (z : x = 0) => d (by
    rwa [z, exists_integral_commutator_expansion, ad_zero_2, zero_mulVec, ← two_smul ℂ, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h2), h1,
    h2.trans (two_nsmul a).symm, h3.trans (congrArg _ (two_nsmul b).symm)⟩
  have k : ∀ (z : ℂ) v, v ≠ 0 → ad L ℂ x *ᵥ v = z • v → ∃ j ≤ (2 * n) ^ 2, z ^ 2 = (j : ℕ) := fun z v v0 u => by
    obtain ⟨k, rfl⟩ := (M.valuation_comparison_of_relations (V := M.G L) t v0 u).1
    have := with_top_add_lt_add_of_lt_of_le t v0 u
    have := with_top_add_lt_add_of_lt_of_le t.symm (k := -k) v0 ((neg_lie _ _).trans ((congrArg _ u).trans (by
      rw [Int.cast_neg]; exact (neg_smul (k : ℂ) v).symm)))
    exact ⟨k.natAbs ^ 2, Nat.pow_le_pow_left (by omega) 2, by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]⟩
  have k' : ∀ μ ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots, ∃ j ≤ (2 * n) ^ 2, μ = (j : ℕ) := fun μ u => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
    obtain ⟨v, v0, w⟩ := (aeval_eq_zero_iff_of_split _ _).1 u
    by_cases c : ad L ℂ x *ᵥ v + z • v = 0
    · exact neg_sq z ▸ k (-z) v v0 ((eq_neg_of_add_eq_zero_left c).trans (neg_smul z v).symm)
    · exact k z _ c (by rw [mulVec_add, mulVec_mulVec, w, mulVec_smul, smul_add, smul_smul, sq, add_comm])
  choose! j derivation_coordinate_eq_sum deriv_eq_sub_base_value using k'
  have u : (4 : ℂ) ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots := (aeval_eq_zero_iff_of_split _ _).2 ⟨a, d, by
    rw [← mulVec_mulVec, show _ *ᵥ a = _ from h2, mulVec_add, show _ *ᵥ a = _ from h2]; module⟩
  refine ⟨_, (Nat.pos_of_ne_zero fun z => by simpa [z] using deriv_eq_sub_base_value 4 u).trans_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem j u)),
    (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 derivation_coordinate_eq_sum)).trans (Nat.mul_le_mul_right _ (by simpa using elliptic_relation_descent _)), ?_⟩
  rw [killing_pairing_ne_zero, dot_killing_mul_vec_eq_trace_2, trace_eq_sum_roots_charpoly, Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ ((Multiset.map_id _).symm.trans (Multiset.map_congr rfl deriv_eq_sub_base_value))
theorem AuxiliaryHypotheses.low_weight_matrix_action (h : AuxiliaryHypotheses L S P) (s : InvariantLieSubalgebra L S) : ∃ x a b, P *ᵥ x = x ∧ P *ᵥ a = a ∧ a ≠ 0 ∧ exists_integral_commutator_expansion L a b = x ∧ exists_integral_commutator_expansion L x a = a + a ∧
    exists_integral_commutator_expansion L x b = -(b + b) := by
  obtain ⟨𝔤, _, _, _, _, j, p, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := h.exists_simple_lie_retract s
  obtain ⟨_, c⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ 𝔤
  obtain ⟨r, ⟨b⟩⟩ := exists_lattice_of_bounded_denominators c
  obtain ⟨i⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤) ⟨fun x y => by
    simpa [Set.range_eq_empty] using b.span_ef.ge (LieSubalgebra.mem_top ⁅x, y⁆)⟩
  have t := b.sl2 i
  exact ⟨j (b.h i), j (b.e i), j (b.f i), by rw [← deriv_eq_sub_base_value, derivation_coordinate_eq_sum], by rw [← deriv_eq_sub_base_value, derivation_coordinate_eq_sum], fun z => t.e_ne_zero (by rw [← derivation_coordinate_eq_sum (b.e i), z, map_zero]),
    by rw [← tensor_valuation_bound, t.2], by rw [← tensor_valuation_bound, t.3, two_nsmul, map_add], by rw [← tensor_valuation_bound, t.4, two_nsmul, map_neg, map_add]⟩
theorem exi_104 (s : InvariantLieSubalgebra L S) (s' : InvariantLieSubalgebra L' S') (h : AuxiliaryHypotheses L S P) (h' : AuxiliaryHypotheses L' S' e) (a1 : ∀ a b, A *ᵥ exists_integral_commutator_expansion L a b = exists_integral_commutator_expansion L' (A *ᵥ a) (A *ᵥ b))
    (a2 : ∀ a ∈ S, A *ᵥ a ∈ S') (a3 : ∀ b, ∃ a ∈ S, (e * A) *ᵥ a = e *ᵥ b) (d : e * A * P ≠ 0) {κ : transform_compatible n ℂ} {κ' : transform_compatible n' ℂ}
    (k : scaled_mul_mem_filtration L ℂ * κ = 1) (k' : κ' * scaled_mul_mem_filtration L' ℂ = 1) : (∀ a ∈ S, (e * A) *ᵥ a = (e * A) *ᵥ P *ᵥ a) ∧ ∃ g : InvolutionPreservingRepresentation n n' ℂ, g * e = g ∧
      P * g = g ∧ g * (e * A * P) = P ∧ ∃ m m' : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ (m : ℂ) • P = (m' : ℂ) • (g * κ' * (gᵀ * scaled_mul_mem_filtration L ℂ)) := by
  have f1 : ∀ a ∈ S, ∀ b, (e * A) *ᵥ exists_integral_commutator_expansion L a b = exists_integral_commutator_expansion L' ((e * A) *ᵥ a) ((e * A) *ᵥ b) := fun a u b => by
    simp only [← mulVec_mulVec, a1, h'.hom s' (s'.sub _ (a2 a u))]
  have f2 : ∀ a, e *ᵥ (e * A) *ᵥ a = (e * A) *ᵥ a := fun a => by rw [← mulVec_mulVec, h'.eval_product_coeff_relation]
  generalize e * A = f at a3 d f1 f2
  obtain ⟨v, v0⟩ : ∃ v, f *ᵥ P *ᵥ v ≠ 0 := not_forall.1 fun z => d (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, z, zero_mulVec])
  have map_ring_bifiltration_exp_mul_exp : ∀ b, P *ᵥ b = b → f *ᵥ b = 0 → b = 0 := fun b u w => by_contra fun z => v0 (h.min (LinearMap.ker f.mulVecLin)
    (fun a u b (w : f *ᵥ b = 0) _ => (f1 a u b).trans (by rw [w, exists_integral_commutator_expansion, mulVec_zero])) b w u z v)
  have lie_bracket_matrix_intertwine : ∀ w, ∃ b, f *ᵥ P *ᵥ b = e *ᵥ w := h'.min (LinearMap.range (f.mulVecLin.comp P.mulVecLin)) (fun a u _ ⟨b, w⟩ t =>
    (a3 a).elim fun c o => ⟨exists_integral_commutator_expansion L c b, show f *ᵥ P *ᵥ _ = _ by
      rw [h.commute_local_parameter_pow s (s.sub c o.1), f1 c o.1, o.2, h'.arithmeticAction_1 s' (s'.sub a u) t, ← w]; rfl⟩) _ ⟨v, rfl⟩ (f2 _) v0
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ : ∃ g : InvolutionPreservingRepresentation n n' ℂ, g * e = g ∧ P * g = g ∧ f * g = e := by
    choose r hr using fun i => lie_bracket_matrix_intertwine (Pi.single i 1)
    refine ⟨P * (of r)ᵀ * e, by rw [Matrix.mul_assoc, h'.id], by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.id], ?_⟩
    rw [← Matrix.mul_assoc, show f * (P * (of r)ᵀ) = e from ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]; exact hr i, h'.id]
  have level_subgroup_of_matrix_and_polynomial : g * (f * P) = P := ext_iff_mulVec.2 fun w => sub_eq_zero.1 (map_ring_bifiltration_exp_mul_exp _ (by
    rw [mulVec_sub, h.eval_product_coeff_relation, mulVec_mulVec, ← Matrix.mul_assoc, g2]) (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, lift_compatibility_of_intertwining, ← mulVec_mulVec, ← mulVec_mulVec, f2, sub_self]))
  have t1 : ∀ a b, killing_pairing_ne_zero L ((P * κ * (fᵀ * scaled_mul_mem_filtration L' ℂ * f)) *ᵥ b) a = killing_pairing_ne_zero L' (f *ᵥ b) (f *ᵥ P *ᵥ a) := fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.uniform_bound_self_adjoint_integral_matrix, killing_pairing_ne_zero, scaled_pairing_comm, mulVec_mulVec _ (scaled_mul_mem_filtration L ℂ), k, one_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, scaled_pairing_comm]
  obtain ⟨z, t2⟩ := h.det_eq_schur_complement_of_one (P * κ * (fᵀ * scaled_mul_mem_filtration L' ℂ * f)) fun b u => ⟨by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, h.id], fun a w => s.ext fun c => by
      rw [t1, f1 a w, killing_pairing_ne_zero, killing_pairing_ne_zero, ad_skew_adjoint, ad_skew_adjoint, ← killing_pairing_ne_zero, ← killing_pairing_ne_zero, t1, ← exists_integral_commutator_expansion, ← exists_integral_commutator_expansion, h.commute_local_parameter_pow s (s.sub a w), f1 a w]⟩
  have matrix_submodule_bound_combined : ∀ a b, killing_pairing_ne_zero L' (f *ᵥ P *ᵥ b) (f *ᵥ P *ᵥ a) = z * killing_pairing_ne_zero L (P *ᵥ b) a := fun a b => by
    rw [← t1, mulVec_mulVec, t2, smul_mulVec, killing_pairing_ne_zero, smul_dotProduct, smul_eq_mul]
  have integral_base_of_positive_level : scaled_mul_mem_filtration L' ℂ * (f * P) = z • (gᵀ * scaled_mul_mem_filtration L ℂ) := Matrix.ext fun i j => by
    have := matrix_submodule_bound_combined (Pi.single j 1) (g *ᵥ Pi.single i 1)
    rw [mulVec_mulVec _ P, g2, mulVec_mulVec _ f, lift_compatibility_of_intertwining, h'.uniform_bound_self_adjoint_integral_matrix, f2, killing_pairing_ne_zero, killing_pairing_ne_zero, ← vecMul_transpose g, ← dotProduct_mulVec] at this
    simp only [mulVec_mulVec] at this
    simp only [single_dotProduct, one_mul, mulVec_single_one] at this
    exact this
  obtain ⟨x, a, b, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds, index_le_threshold⟩ := h.low_weight_matrix_action s
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := exi_200 cubic_parameter_bound delta_le_initial_mul_pow_two differential_criterion_of_chordal_bounds index_le_threshold
  obtain ⟨m', -, -, number_field_polynomial_data_2⟩ := exi_200 (L := L') (x := f *ᵥ x) (b := f *ᵥ b) (mt (map_ring_bifiltration_exp_mul_exp a deformed_anticommutator) cubic_parameter_bound) (by rw [← f1 a (deformed_anticommutator ▸ h.le a), delta_le_initial_mul_pow_two])
    (by rw [← f1 x (x1 ▸ h.le x), differential_criterion_of_chordal_bounds, mulVec_add]) (by rw [← f1 x (x1 ▸ h.le x), index_le_threshold, mulVec_neg, mulVec_add])
  refine ⟨fun a u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (h'.eq_zero_of_fixed_commutator_vanishes s' (f2 _) fun w t => (lie_bracket_matrix_intertwine w).elim fun c o => ?_)),
    g, g1, g2, level_subgroup_of_matrix_and_polynomial, m, m', m1, dot_product_singleton_words, ?_⟩
  · rw [← t, ← o, ← f1 _ (h.le c), exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, ad_sub_1, sub_mulVec, ← exists_integral_commutator_expansion, h.arithmeticAction_1 s (s.sub a u) (h.eval_product_coeff_relation c), sub_self, neg_zero, mulVec_zero]
  · have := matrix_submodule_bound_combined x x
    rw [x1, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, mul_comm] at this
    rw [this, mul_smul, ← Matrix.mul_smul (g * κ'), ← integral_base_of_positive_level, Matrix.mul_assoc g, ← Matrix.mul_assoc κ', k', Matrix.one_mul, level_subgroup_of_matrix_and_polynomial]

variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ}
theorem of_real_matrix_mul_1 {a b c : ℕ} (A : InvolutionPreservingRepresentation a b ℚ) (B : InvolutionPreservingRepresentation b c ℚ) : com_124 (A * B) = com_124 A * com_124 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem mul_complexified_inverse (D : IsHypersurfacePresentation) : scaled_mul_mem_filtration D.L ℂ * com_124 (scaled_mul_mem_filtration D.L ℚ)⁻¹ = 1 := by
  rw [show scaled_mul_mem_filtration D.L ℂ = com_124 (scaled_mul_mem_filtration D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← of_real_matrix_mul_1,
    mul_nonsing_inv _ (killing_det_ne_zero D.mem).isUnit]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem mul_vec_eq_on_span {m : ℕ} {A B : InvolutionPreservingRepresentation m D.n ℂ} (h : ∀ a ∈ U, A *ᵥ rational_to_complex_linear D.n a = B *ᵥ rational_to_complex_linear D.n a) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, A *ᵥ a = B *ᵥ a :=
  (linear_map_mem_of_span (S := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem subalgebra_compatible_of_orthogonal (o : D.lie_subspace_compatible U y) (s : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral U)) {B : ℕ} (b : 0 < B) (h : ∀ P, AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral U) P → representation_bound B P) :
    ∃ N ≤ B ^ D.n, D.subalgebra_compatibility U N := by
  obtain ⟨T, t0, t1, t2⟩ := s.exists_approx_of_decomposition_invariant
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := representation_bound_sum (f := id) (fun P u => h P ((t1 P).1 u)) b t0
  refine ⟨N, power_growth_estimate_of_le_pow, n1, fun a => ?_⟩
  obtain ⟨v, v1, v2⟩ := exists_orthogonal_projection_1 U (fun _ => local_approximation_bound.eq_zero_of_residue_pairings o) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)
  have e1 : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, killing_pairing_ne_zero D.L (rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - v)) x = 0 := fun x u => (toBilin'_apply' _ _ _).symm.trans
    ((linear_map_mem_of_span (S := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℂ) _))).2 (fun c w => (toBilin'_apply' _ _ _).trans (by
      simpa [rational_to_complex_linear, scaled_mul_mem_filtration, mulVec, dotProduct] using congrArg (Rat.cast (K := ℂ)) (v2 c w))) u)
  have e2 : (∑ P ∈ T, id P) *ᵥ rational_to_complex_linear D.n (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = rational_to_complex_linear D.n v := by
    rw [sum_mulVec, ← t2 _ (ex_mem_closed_unit_ball v1)]
    exact Finset.sum_congr rfl fun P u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.faithful_killing_representation fun x => (((t1 P).1 u).uniform_bound_self_adjoint_integral_matrix _ _).trans
      (map_sub (rational_to_complex_linear D.n) _ _ ▸ e1 _ (((t1 P).1 u).le x))))
  have spe_100 : ∀ i, ∃ z : ℤ, (z : ℚ) = N * v i := fun i => IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) (algebraMap ℚ ℂ).injective).1
      (show IsIntegral ℤ (algebraMap ℚ ℂ (N * v i)) by
      rw [map_mul, map_natCast, show algebraMap ℚ ℂ (v i) = _ from (congrFun e2 i).symm, mulVec, dotProduct, Finset.mul_sum]
      exact IsIntegral.sum _ fun j _ => mul_assoc (N : ℂ) _ _ ▸ (polynomial_bound_by_sixth_power i j).mul ((congrArg _ (Rat.cast_intCast (α := ℂ) (a j))).mpr
        (is_integral_int_cast_complex (a j)))))
  choose z hz using spe_100
  have finite_prime_condition_of_max_valuation_diff : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z = (N : ℚ) • v := funext hz
  exact ⟨z, finite_prime_condition_of_max_valuation_diff ▸ U.smul_mem _ v1, fun x u => by rw [finite_prime_condition_of_max_valuation_diff, ← smul_sub, smul_dotProduct, v2 x u, smul_zero]⟩

end finite_scale_index.indexed_polynomial_row.R
