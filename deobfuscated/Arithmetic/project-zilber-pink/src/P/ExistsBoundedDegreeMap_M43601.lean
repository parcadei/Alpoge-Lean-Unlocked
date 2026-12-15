import P.ExistsUniformLocalOscillationBound_M24643

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : coefficient_family_condition_1 r} {s : Finset (coefficient_family_condition_1 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} (w : PositiveCartanMatrix A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w c
theorem exists_intertwining_pair_matrix {η : Fin r → ℂ} (eta_pos : ∀ i, η i ≠ 0) (m₀ : coefficient_family_condition_1 r) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : x.det = 1) :
    (∀ m ∈ s, exi_103 A ϖ g m = {0} → ZeroFreePolydisc A ϖ s g x * pair_indexed_matrix s g m = pair_indexed_matrix s g m * x) ∧
    (∀ C, FilteredCoefficientConditions (local_number_field_estimate A ϖ s col (univ.image g)) C → C * ZeroFreePolydisc A ϖ s g x = ZeroFreePolydisc A ϖ s g x * C) ∧
    (∀ W : Submodule ℂ (InvolutionPreservingRepresentation s), (∀ X ∈ local_number_field_estimate A ϖ s col (univ.image g), RationalBoxApproximation X W) → ∃ G', G' * ZeroFreePolydisc A ϖ s g x = 1 ∧ NormalizedWeightCoordinates W (ZeroFreePolydisc A ϖ s g x) G') ∧
    ∀ y, yᵀ * (diagonal fun k => ∏ i, η i ^ (m₀ + scaled_product_le g k) i) * x = (diagonal fun k => ∏ i, η i ^ (m₀ + scaled_product_le g k) i) →
      (ZeroFreePolydisc A ϖ s g y)ᵀ * (diagonal fun p : s => ∏ i, η i ^ p.1 i) * ZeroFreePolydisc A ϖ s g x = diagonal fun p : s => ∏ i, η i ^ p.1 i := by
  have ad : ∀ u v : coefficient_family_condition_1 r, ∏ i, η i ^ (u + v) i = (∏ i, η i ^ u i) * ∏ i, η i ^ v i := fun u v => by
    simp only [Pi.add_apply, zpow_add₀ (eta_pos _), prod_mul_distrib]
  have nz : ∀ u : coefficient_family_condition_1 r, ∏ i, η i ^ u i ≠ 0 := fun u => prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (eta_pos i)
  revert x
  refine special_linear_induction ?_ fun a b t x norm_bound_operator_action ⟨ist_101, ite_101, ite_102, fou_104⟩ => ?_
  · rw [polydisc_one w c]
    refine ⟨by simp, by simp, fun W _ => ⟨1, by simp [NormalizedWeightCoordinates]⟩, fun y e => ?_⟩
    rw [transpose_eq_one.1 ((isUnit_diagonal.2 (Pi.isUnit_iff.2 fun k => (nz _).isUnit)).mul_right_cancel
      ((mul_one _).symm.trans (e.trans (one_mul _).symm))), polydisc_one w c]
    simp
  have ne : a ≠ b := by rintro rfl; simp [SplitLieQuotient] at norm_bound_operator_action
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := scale_operator_mem_and_square_zero (g := g) w norm_bound_operator_action
  rw [transform_mul_transvection w c norm_bound_operator_action]
  refine ⟨fun m u e => ?_, fun C k => Commute.mul_right (ite_101 C k) ((Commute.one_right C).add_right (Commute.smul_right (k _ n1) t)),
    fun W k => ?_, fun y e => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, mul_pair_matrix_eq_mul_single w c u e ne, ← Matrix.mul_assoc, ← ist_101 m u e,
      Matrix.mul_assoc, transvection, Matrix.mul_add _ 1, Matrix.mul_one, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  · obtain ⟨G', g1, g2⟩ := ite_102 W k
    refine ⟨_, ?_, g2.mul (finite_polynomial_system_estimate (k _ n1) power_growth_estimate_of_le_pow t)⟩
    rw [mul_assoc, ← mul_assoc G', g1, one_mul]
    simp [add_mul, mul_add, power_growth_estimate_of_le_pow]
  have k := diagonal_intertwining (s := s) (g := g) (a := a) (b := b) (d := fun p => ∏ i, η i ^ p.1 i)
    (d' := (∏ i, η i ^ (scaled_product_le g b - scaled_product_le g a) i) • fun p => ∏ i, η i ^ p.1 i) fun p q e => by rw [e, ad, mul_comm]; rfl
  have k' : ∏ i, η i ^ (m₀ + scaled_product_le g b) i = (∏ i, η i ^ (m₀ + scaled_product_le g a) i) * ∏ i, η i ^ (scaled_product_le g b - scaled_product_le g a) i := by
    rw [← ad, add_add_sub_cancel]
  have z := nz (scaled_product_le g b - scaled_product_le g a)
  generalize ∏ i, η i ^ (scaled_product_le g b - scaled_product_le g a) i = κ at k k' z
  have := fou_104 (y * transvection b a (t / κ)) (by
    have := congrArg (· * transvection a b (-t)) e
    simp only [mul_assoc, transvection_mul_transvection_same _ _ ne, add_neg_cancel, transvection_zero, mul_one] at this
    rw [transpose_mul, mul_assoc, mul_assoc, this]
    ext i j
    simp only [transvection, transpose_add, transpose_one, transpose_single, mul_add, add_mul, mul_one, one_mul, ← mul_assoc,
      single_mul_mul_single, diagonal_apply_ne _ ne.symm, Matrix.add_apply, mul_diagonal, diagonal_mul, single_apply]
    grind)
  rw [← mul_one y, ← transvection_zero b a, ← add_neg_cancel (t / κ), ← transvection_mul_transvection_same _ _ ne.symm,
    ← mul_assoc y, transform_mul_transvection w c norm_bound_operator_action.symm, transpose_mul, mul_assoc _ _ᵀ, mul_assoc, ← mul_assoc _ (ZeroFreePolydisc A ϖ s g x), this]
  simp only [transpose_add, transpose_one, transpose_smul, transpose_scale_dominates, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc, k, diagonal_smul]
  simp only [mul_assoc, power_growth_estimate_of_le_pow, mul_zero, smul_zero]
  match_scalars <;> field_simp <;> ring

omit w c
theorem exists_bounded_degree_map : sized_presentation_condition := by
  intro r A ϖ s col E η μ w hη _ I' π n g ⟨⟨c, _, h_loc_384⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : exi_103 A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (adjacent_indicator_difference w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, sum_109 I' (m + (scaled_product_le g b - scaled_product_le g a)) = sum_109 I' m := fun m a b => sum_compl_coordinates_add.trans (add_eq_left.2 (sum_eq_zero
    fun j u => partial_sum_sub_eq_zero_off_image j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => h_loc_384 i) j v)))
  have o' : ∀ m k, sum_109 I' (m + scaled_product_le g k) = sum_109 I' m := fun m k => by simpa [scaled_product_zero] using o m 0 k
  let U' : Finset s := {p | Even (sum_109 I' p.1 + π) ∧ #(exi_103 A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (sum_109 I' p.1 + π) ∧ #(exi_103 A ϖ g p) = 1 := by simp [U']
  have bounded_polynomial_projection : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (sum_109 I' m + π) ∧ exi_103 A ϖ g m = {0}) ∧ exi_103 A ϖ g p = {k} ∧ p.1 = m + scaled_product_le g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (oscillation_fiber_eq_singleton w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (oscillation_fiber_eq_singleton w c p.2 e 0).2⟩, e, by simp [scaled_product_zero]⟩
  have pB : ∀ m ∈ s, Even (sum_109 I' m + π) → exi_103 A ϖ g m = {0} → weighted_derivative_sequence U' * pair_indexed_matrix s g m = pair_indexed_matrix s g m := fun m a b e => Matrix.ext fun p k => by
    rw [weighted_derivative_sequence, diagonal_mul, pair_indexed_matrix, of_apply]
    by_cases q : p.1 = m + scaled_product_le g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (polynomial_sum_range_bound w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have bounded_weighted_family_estimate : ∀ C, FilteredCoefficientConditions (local_number_field_estimate A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → exi_103 A ϖ g p = exi_103 A ϖ g q := fun C k p q z =>
    oscillation_bound_congr fun i => (w.weight_eq_of_entry_ne_zero (k _ (coordinates_mem_of_support (w.projector_single_of_mem (mem_image_of_mem g (mem_univ i))).2)) z).1
  have h_loc_11205 : FilteredCoefficientConditions (local_number_field_estimate A ϖ s col (univ.image g)) (weighted_derivative_sequence U') := coefficient_conditions_image w fun a b ne => (diagonal_intertwining fun p q e => by
    have := (differential_valuation_family_mono w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, index_set_erase_insert w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (polynomial_sum_range_bound w c h₀ c₀ k).1⟩
  have block_diagonal_adjoint : ∀ x : InvolutionPreservingRepresentation s, x.submatrix u u = (pair_indexed_matrix s g m₀)ᵀ * x * pair_indexed_matrix s g m₀ := fun x => Matrix.ext fun a b =>
    ((mul_pair_indexed_matrix_apply w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (mul_pair_indexed_matrix_apply w c h₀ c₀ _ _ a))).symm
  refine ⟨U', ⟨fun p a => map_mem_up_iff.2 ((mU p).1 a).1, h_loc_11205, fun C k => exists_field_containing_roots fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    exists_field_containing_roots fun p q z => ?_, ZeroFreePolydisc A ϖ s g (of fun a b => .X (u a, u b)), ?_⟩
  · have a := fun j m => (w.weight_eq_of_entry_ne_zero (k _ (coordinates_mem_of_support (w.projector_single_of_mem (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, oscillation_bound_congr fun i => a _ (h_loc_384 i)]
    grind
  · refine (((w.cont_diff_at_smul_fderiv_apply cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (weighted_derivative_sequence U'))) inf_le_left fun Y a Z b => ⟨w.exists_simple_lie_retract Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * weighted_derivative_sequence U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← h_loc_11205 Y a, ← mul_assoc Z, show Z * weighted_derivative_sequence U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (coordinates_mem_of_support (w.projector_single_of_mem (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [basis_action_eq_diagonal, weighted_derivative_sequence, mU, e₀, c₀, s₀ _] at this
  · simp only [weighted_derivative_sequence, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨shifted_commutator_sandwich_eq_zero, m, a1, a2, a3, le_one_sub_inv_mul⟩, l, m', evr_100, blm_100, def_100, par_102⟩ := And.intro (bounded_polynomial_projection p z.1.1.1) (bounded_polynomial_projection q z.2.1)
    have st : ∀ m ∈ s, exi_103 A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [adjacent_indicator_difference w c a, e]
    simp only [le_one_sub_inv_mul, par_102, add_dotProduct, singleton_injective (a3.symm.trans ((bounded_weighted_family_estimate C k p q z.1.2).trans def_100)),
      iso _ ⟨σ, rfl⟩ m a1 m' evr_100 a2.1 blm_100.1 (st m a1 a2.2) (st m' evr_100 blm_100.2)]
  intro G
  have h_loc_16674 : ∀ x, G x = ZeroFreePolydisc A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, ZeroFreePolydisc, map_apply, of_apply]
    split_ifs
    · refine (map_matrix_coefficient (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [h_loc_16674]
  refine ⟨by rw [block_diagonal_adjoint, Matrix.mul_one, transpose_pair_matrix_mul_self w c h₀ c₀, polydisc_one w c], fun x x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two => ?_⟩
  have h_mem_1595 : ∀ m ∈ s, Even (sum_109 I' m + π) → exi_103 A ϖ g m = {0} → x * pair_indexed_matrix s g m = pair_indexed_matrix s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, weighted_derivative_sequence, diagonal_transpose] at t
    have := congrArg (· * pair_indexed_matrix s g m₀) (deformed_anticommutator (pair_indexed_matrix s g m * (pair_indexed_matrix s g m₀)ᵀ) (coefficient_conditions_image w fun a' b' ne => by
      rw [← Matrix.mul_assoc, mul_pair_matrix_eq_mul_single w c a e ne, Matrix.mul_assoc, ← transpose_scale_dominates, ← transpose_mul, mul_pair_matrix_eq_mul_single w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (weighted_derivative_sequence U'), pB m a b e, Matrix.mul_assoc (pair_indexed_matrix s g m), weighted_derivative_sequence, t] at this
    simpa only [block_diagonal_adjoint, Matrix.mul_assoc, transpose_pair_matrix_mul_self w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine delta_le_initial_mul_pow_two _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← transpose_pair_matrix_mul_self w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := pair_indexed_matrix s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, h_mem_1595 _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (sum_109 I' p.1 + π) ∧ exi_103 A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (sum_109 I' p.1 + π) ∧ #(exi_103 A ϖ g p) = 1} := fun z => ⟨⟨_, (polynomial_sum_range_bound w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (polynomial_sum_range_bound w c z.2.1.2 z.2.2.2 z.1).2⟩
    have embed_doubled_index : ∀ (a b : M) k l, a.1.1 + scaled_product_le g k = b.1.1 + scaled_product_le g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((polynomial_sum_range_bound w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (polynomial_sum_range_bound w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have differential_criterion_of_chordal_bounds : ∀ p q : s, ¬ (Even (sum_109 I' q.1 + π) ∧ #(exi_103 A ϖ g q) = 1) → x p q = (1 : InvolutionPreservingRepresentation s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [weighted_derivative_sequence, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (differential_criterion_of_chordal_bounds p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (sum_109 I' p.1 + π) ∧ #(exi_103 A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (differential_criterion_of_chordal_bounds _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (embed_doubled_index _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, le_one_sub_inv_mul⟩ := bounded_polynomial_projection _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext le_one_sub_inv_mul.symm)⟩⟩)] at cubic_parameter_bound
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (h_mem_1595 _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (mul_pair_indexed_matrix_apply w c b.2.1.2 b.2.2.2 x _ b.1)))).trans cubic_parameter_bound
    simp [mul_apply, pair_indexed_matrix, e, embed_doubled_index, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_intertwining_pair_matrix w c eta_pos m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, projection_eq_of_bracket_eq_zero, fun y e => transpose_mul_form_eq_form_mul _ ?_⟩
  · rw [weighted_derivative_sequence, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, le_one_sub_inv_mul⟩ := bounded_polynomial_projection q a
      rw [show q = ⟨_, (polynomial_sum_range_bound w c a1 a2.2 k).1⟩ from Subtype.ext le_one_sub_inv_mul, ← mul_pair_indexed_matrix_apply w c a1 a2.2 x, ← mul_pair_indexed_matrix_apply w c a1 a2.2 (ZeroFreePolydisc A ϖ s g _),
        p1 m a1 a2.2, h_mem_1595 m a1 a2.1 a2.2]
    · simp
  have hB : (pair_indexed_matrix s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + scaled_product_le g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      pair_indexed_matrix s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, pair_indexed_matrix, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, block_diagonal_adjoint yᵀ, Matrix.mul_assoc _ (pair_indexed_matrix s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (pair_indexed_matrix s g m₀),
    ← h_mem_1595 _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    transpose_pair_matrix_mul_self w c h₀ c₀, Matrix.one_mul]

end finite_scale_index.bounded_affine_hypersurface_realization
