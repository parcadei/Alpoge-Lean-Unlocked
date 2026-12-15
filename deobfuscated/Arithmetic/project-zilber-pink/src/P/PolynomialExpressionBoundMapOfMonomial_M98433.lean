import P.SquareCornerBounds_M00159
import P.FgAdjoinAndIsTranscendenceBasis_M97268
import P.MatrixBoundsOfEntrywiseApprox_M39406
import P.ExistsCentralizerRepresentative_M78571

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.FieldMatrixSubspaces
open Matrix finite_scale_index finite_scale_index.L
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)

variable {B j R : ℕ} {q : ℚ}
theorem height_axioms_inv (h : HeightAxioms B q) : HeightAxioms B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem log_height_prod_le_1 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, HeightAxioms B (f i)) : HeightAxioms (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact height_axioms_mul (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : ContainsSpecialLinear_1 R) (l : Fintype.card κ ≤ R) (h : rational_matrix_bound j R M)
include g l h
theorem det_mem_residue_subgroup : residue_subgroup (j + 5) R M.det := by
  rw [det_apply]
  refine residue_subgroup.pol_100 g (Fintype.card_perm (α := κ) ▸ (Le.measure_singleton_eq_zero l).norm_group_error_le) fun σ => ?_
  have : residue_subgroup (j + 2) R (∏ i, M (σ i) i) := ⟨_, log_height_prod_le_1 _ fun i => (h _ i).differential_elimination_bound g, Le.pow (fun _ => le_rfl) (.measure_singleton_eq_zero l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.exi_106
theorem rational_matrix_bound_inv : rational_matrix_bound (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine rational_matrix_bound.smul ((det_mem_residue_subgroup g l h).imp fun _ a => ⟨height_axioms_inv a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ det_mem_residue_subgroup g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [residue_subgroup.tendsto_of_flat_valuation_transfer, residue_subgroup.computable_ite False residue_subgroup.tendsto_of_flat_valuation_transfer, h u v]
end
theorem polynomial_expression_bound_map_of_monomials : intermediate_field_elimination_condition_1 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := exists_column_submatrix_factorization A
  have m : ∀ j, rational_matrix_bound j R (A.submatrix id f) := fun j x y => .measure_singleton_eq_zero (h _ _) le_rfl
  have t : ∀ j, rational_matrix_bound j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => residue_subgroup.con_101 (k := 0) g (rational_matrix_bound.mul g (l.trans lb) (rational_matrix_bound.mul g (l.trans lb) (fun x y => rational_matrix_bound.tendsto_of_flat_valuation_transfer x (f y))
    (rational_matrix_bound_inv g (l.trans lb) (rational_matrix_bound.mul g la (t 0) (m 0)))) (t _) x y)⟩
theorem rational_matrix_bound_ad {n R' : ℕ} {L : IntegralLieBracket n} (s : projective_point_field_condition L R') (g : ContainsSpecialLinear_1 R) (l : R' ≤ R) {v : complex_coordinate_condition n ℚ} (h : ∀ i, residue_subgroup j R (v i)) :
    rational_matrix_bound (j + 4) R (ad L ℚ v) := rational_matrix_bound.pol_100 g ((Fintype.card_fin n).trans_le (s.1.trans l)) fun i => rational_matrix_bound.smul (h i) fun x y =>
  .measure_singleton_eq_zero (height_le_of_embedding_bounds ((s.2 i x y).trans (Nat.cast_le.2 l)) (lt_of_lt_of_le (by norm_num) g)) le_rfl
theorem proj_comp_smul_add (lin : intermediate_field_elimination_condition_1) {a : Type} [Fintype a] {n k : ℕ} (g : ContainsSpecialLinear_1 R) (la : Fintype.card a ≤ E k R) (l : n ≤ R) {A : Matrix a (Fin n) ℚ}
    (h : ∀ x y, HeightAxioms (E k R) (A x y)) : ∃ π : transform_compatible n ℚ, rational_matrix_bound 6 (E (k + 1) R) π ∧ (∀ i, A *ᵥ πᵀ i = 0) ∧ ∀ (K : Type) [Field K] [CharZero K]
      (v : complex_coordinate_condition n K), A.map (Rat.castHom K) *ᵥ v = 0 → v = ∑ i, v i • fun x => (πᵀ i x : K) := by
  obtain ⟨G, e, p⟩ := lin a _ _ A (g.E k) la ((Fintype.card_fin n).trans_le (PolynomialMatrix_4.exists_alg_hom_of_relations k l)) h
  refine ⟨1 - G * A, rational_matrix_bound.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (rational_matrix_bound.mul (j := 0) (g.E _) (PolynomialMatrix_4.up la k.le_succ) (fun x y => .measure_singleton_eq_zero (p x y) le_rfl) fun x y =>
    .measure_singleton_eq_zero (h x y) (PolynomialMatrix_4.exp_bound_mono k.le_succ R)), fun i => funext fun x => show (A * (1 - G * A : transform_compatible n ℚ) : Matrix a (Fin n) ℚ) x i = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]; rfl, fun K _ _ v z => ?_⟩
  have : (1 - G * A).map (Rat.castHom K) *ᵥ v = v := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, z, mulVec_zero, sub_zero]
  exact this.symm.trans (funext fun x => by simp [mulVec, dotProduct, mul_comm])
theorem uniform_bounds_of_certificates : analytic_polynomial_of_lie_reduction := fun lin D R ⟨g, s, y, m, b⟩ => by
  choose a a1 a2 using fun i => matrix_bound_of_compatible_representation g (b i)
  obtain ⟨v, wed_100⟩ : ∃ v : complex_coordinate_condition D.n ℚ, ∀ i, (a i / (R ^ 8 : ℕ) : ℚ) = v i := ⟨_, fun _ => rfl⟩
  have p : ∀ i, residue_subgroup 4 R (v i) := fun i => ⟨_, exists_bounded_fraction_1.2 ⟨a i, _, a1 i, pow_pos (lt_of_lt_of_le (by norm_num) g) 8,
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) g)).trans (Nat.le_succ _), (wed_100 i).symm⟩,
    (((Le.measure_singleton_eq_zero (j := 0) le_rfl).pow .exists_exponential_counting_parameters).mul (.measure_singleton_eq_zero le_rfl)).add .exists_exponential_counting_parameters⟩
  simp only [wed_100] at a2
  obtain ⟨x, x1, -, deformed_anticommutator, cubic_parameter_bound⟩ := SeparatingCoordinateFamily.exists_centralizer_representative D y m (cartier_operator_of_perfect_field v) (by
    have := mab_100 g s.1 (c := fun i => (D.L.c i).map Int.cast) (fun i j k => by rw [map_apply]; exact_mod_cast s.2 i j k) b (w := cartier_operator_of_perfect_field v - y) a2
    rwa [show (of fun i j => _) = scaled_mul_mem_filtration D.L ℝ from Matrix.ext fun i j => by simp [scaled_mul_mem_filtration, trace, mul_apply]] at this)
  have c := (Fintype.card_fin D.n).trans_le s.1
  obtain ⟨π, p1, p2, projection_eq_of_bracket_eq_zero⟩ := proj_comp_smul_add lin (k := 1) g (PolynomialMatrix_4.exists_alg_hom_of_relations 1 c) s.1 fun x y => residue_subgroup.con_101 (k := 0) g (rational_matrix_bound_ad s g le_rfl p x y)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := proj_comp_smul_add lin (k := 3) (A := of fun (i : Option (Fin D.n) × Fin D.n) => ad D.L ℚ (i.1.elim v πᵀ) i.2) g
    (PolynomialMatrix_4.up (j := 1) (PolynomialMatrix_4.valuation_comparison_of_relations g (by
      rw [Fintype.card_prod, Fintype.card_option]; exact (((Le.measure_singleton_eq_zero (j := 0) c).add .exists_exponential_counting_parameters).mul (.measure_singleton_eq_zero c)).mono))) s.1 fun i k =>
    residue_subgroup.con_101 g (rational_matrix_bound_ad (j := 6) s (g.E 2) (PolynomialMatrix_4.le_expansion 2 R) (fun l => by
      rcases i with ⟨_ | i, _⟩
      exacts [.measure_singleton_eq_zero (residue_subgroup.con_101 (k := 0) g (p l)) (PolynomialMatrix_4.exp_bound_mono one_le_two R), p1 l i]) i.2 k)
  have z : ∀ (i : Option _) l, ad D.L ℚ (i.elim v πᵀ) *ᵥ uᵀ l = 0 := fun i l => funext fun k => congrFun (mem_subfield_of_algebraic_sequence l) (i, k)
  refine ⟨x, uᵀ, ⟨x1, fun k l => ?_, ?_⟩, fun k i => residue_subgroup.con_101 g (u1 i k)⟩
  · rw [projection_eq_of_bracket_eq_zero ℚ (uᵀ k) (z none k), ad_sum_1, sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [ad_smul_of_comm_ring, smul_mulVec]; exact smul_eq_zero_of_right _ (z (some i) l)
  · rw [triple_sub_one_mul_eq_zero ℝ x (funext fun i => congrFun (show exists_positive_trace_ratio (ad D.L ℚ (i.1.elim v πᵀ)) *ᵥ x = 0 by
      rw [← ad_rat_cast_2]
      rcases i with ⟨_ | i, _⟩
      · exact (deformed_anticommutator x x1).2 rfl
      · exact (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2 (cubic_parameter_bound _ ((real_ad_rat _ _).trans ((congrArg cartier_operator_of_perfect_field (p2 i)).trans
          (funext fun _ => Rat.cast_zero)))))) i.2)]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end PolynomialMethods.B.FieldMatrixSubspaces
