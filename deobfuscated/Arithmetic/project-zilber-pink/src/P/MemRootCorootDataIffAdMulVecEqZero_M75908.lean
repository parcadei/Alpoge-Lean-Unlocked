import Mathlib
import P.AlgebraicRatioApproximation_M81238
import P.ScaledMulMemFiltration_M32929
import P.IsTranscendenceBasisSumElim_M75183

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix

section h_arg_11578
variable {n : ℕ}

def real_basis_over_rat : Module.Basis (Module.Free.ChooseBasisIndex ℚ ℝ) ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

def rational_basis_coordinate_1 (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : complex_coordinate_condition n ℝ) : complex_coordinate_condition n ℚ := fun i => real_basis_over_rat.repr (z i) k

theorem coordinate_zero (k : Module.Free.ChooseBasisIndex ℚ ℝ) : rational_basis_coordinate_1 k (0 : complex_coordinate_condition n ℝ) = 0 := by
  funext i; simp [rational_basis_coordinate_1]

theorem coordinate_projection_neg (k : Module.Free.ChooseBasisIndex ℚ ℝ) (z : complex_coordinate_condition n ℝ) : rational_basis_coordinate_1 k (-z) = -rational_basis_coordinate_1 k z := by
  funext i; simp [rational_basis_coordinate_1]

theorem coordinate_projection_mul_vec (k : Module.Free.ChooseBasisIndex ℚ ℝ) (M : transform_compatible n ℚ) (z : complex_coordinate_condition n ℝ) :
    rational_basis_coordinate_1 k (M.map (Rat.cast : ℚ → ℝ) *ᵥ z) = M *ᵥ rational_basis_coordinate_1 k z := by
  funext i
  simp only [rational_basis_coordinate_1, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Rat.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem coordinate_projection_mem {U : RootCorootAxioms n} {z : complex_coordinate_condition n ℝ} (hz : z ∈ derivation_residue_set U) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    rational_basis_coordinate_1 k z ∈ U := by
  obtain ⟨m, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose u hu hcu using fun l => (g l).2
  have e : rational_basis_coordinate_1 k (∑ l, f l • (g l : complex_coordinate_condition n ℝ)) = ∑ l, (real_basis_over_rat.repr (f l) k) • u l := by
    funext i
    simp only [rational_basis_coordinate_1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hcu l]
    simp only [cartier_operator_of_perfect_field]
    rw [show f l * ((u l i : ℚ) : ℝ) = (u l i) • f l by rw [Rat.smul_def, mul_comm], map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact U.sum_mem fun l _ => U.smul_mem _ (hu l)

theorem mem_residue_set_of_all_reductions {U : RootCorootAxioms n} {z : complex_coordinate_condition n ℝ} (h : ∀ k, rational_basis_coordinate_1 k z ∈ U) : z ∈ derivation_residue_set U := by
  classical
  let F := Finset.univ.biUnion fun i => (real_basis_over_rat.repr (z i)).support
  have hz : z = ∑ k ∈ F, real_basis_over_rat k • cartier_operator_of_perfect_field (rational_basis_coordinate_1 k z) := by
    funext i
    have e := real_basis_over_rat.linearCombination_repr (z i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (real_basis_over_rat.repr (z i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (real_basis_over_rat k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, cartier_operator_of_perfect_field, rational_basis_coordinate_1, smul_eq_mul, Rat.smul_def]
    ring
  rw [hz]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h k, rfl⟩)

theorem real_ad_eq_map (L : IntegralLieBracket n) (a : complex_coordinate_condition n ℚ) : ad L ℝ (cartier_operator_of_perfect_field a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, cartier_operator_of_perfect_field, Matrix.sum_apply]

theorem coordinate_projection_adjoint (L : IntegralLieBracket n) (y : complex_coordinate_condition n ℝ) (a : complex_coordinate_condition n ℚ) (k : Module.Free.ChooseBasisIndex ℚ ℝ) :
    rational_basis_coordinate_1 k (ad L ℝ y *ᵥ cartier_operator_of_perfect_field a) = ad L ℚ (rational_basis_coordinate_1 k y) *ᵥ a := by
  rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap y (cartier_operator_of_perfect_field a), real_ad_eq_map, coordinate_projection_neg, coordinate_projection_mul_vec, ← finite_scale_index.L.ad_mul_vec_eq_neg_swap (rational_basis_coordinate_1 k y) a]

theorem rational_embedding_ne_zero {e : complex_coordinate_condition n ℚ} (h : e ≠ 0) : cartier_operator_of_perfect_field e ≠ 0 := fun h0 => h (funext fun i => by
  have := congrFun h0 i; simpa [cartier_operator_of_perfect_field] using this)

theorem rat_cast_bilinear_form (L : IntegralLieBracket n) (e v : complex_coordinate_condition n ℚ) :
    cartier_operator_of_perfect_field e ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ cartier_operator_of_perfect_field v = ((e ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [cartier_operator_of_perfect_field, dotProduct, Matrix.mulVec, scaled_mul_mem_filtration]

theorem exists_integral_multiple_with_denominator (v : complex_coordinate_condition n ℚ) : ∃ (d : ℕ) (a : complex_coordinate_condition n ℤ), 0 < d ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = (d : ℚ) • v := by
  classical
  refine ⟨∏ i, (v i).den, fun i => (((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num, ?_, ?_⟩
  · exact Finset.prod_pos fun i _ => (v i).den_pos
  · funext i
    have hd : (v i).den ∣ ∏ j, (v j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h0 : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_ne_zero
    show (((((∏ j, (v j).den) / (v i).den : ℕ) : ℤ) * (v i).num : ℤ) : ℚ) = ((∏ j, (v j).den : ℕ) : ℚ) * v i
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd h0, ← Rat.mul_den_eq_num]
    field_simp

theorem exists_finite_span_bound (V : RootCorootAxioms n) : ∃ B : ℕ, fib_100.finite_index_span_condition V B := by
  classical
  let bV := Module.finBasis ℚ V
  choose d a hd ha using fun j => exists_integral_multiple_with_denominator ((bV j : V) : complex_coordinate_condition n ℚ)
  let B : ℕ := (Finset.univ : Finset (Fin (Module.finrank ℚ V) × Fin n)).sup fun p => (a p.1 p.2).natAbs
  have hB : ∀ j i, |a j i| ≤ (B : ℤ) := fun j i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun p : Fin (Module.finrank ℚ V) × Fin n => (a p.1 p.2).natAbs)
      (Finset.mem_univ (j, i))
  refine ⟨B, fun w hw => ?_⟩
  have hmem : ∀ j, ((bV j : V) : complex_coordinate_condition n ℚ) ∈
      Submodule.span ℚ {x ∈ V | ∃ a', x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} := by
    intro j
    have hcz : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) ∈ V := by rw [ha j]; exact V.smul_mem _ (bV j).2
    have combine_arithmetic_bounds : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) ∈ Submodule.span ℚ {x ∈ V | ∃ a', x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a' ∧ ∀ i, |a' i| ≤ (B : ℤ)} :=
      Submodule.subset_span ⟨hcz, a j, rfl, hB j⟩
    have e : ((bV j : V) : complex_coordinate_condition n ℚ) = ((d j : ℚ))⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) := by
      rw [ha j, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hd j).ne'), one_smul]
    rw [e]; exact Submodule.smul_mem _ _ combine_arithmetic_bounds
  have hw' := congrArg Subtype.val (bV.sum_repr ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hw'
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
end h_arg_11578

section h_arg_1726
variable (D : IsHypersurfacePresentation)

def transform_root_datum (U : RootCorootAxioms D.n) : RootCorootAxioms D.n := ⨅ b ∈ U, U.comap (-(ad D.L ℚ b)).mulVecLin

theorem mem_normalizer_iff_3 {U : RootCorootAxioms D.n} {a : complex_coordinate_condition D.n ℚ} : a ∈ transform_root_datum D U ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U := by
  simp only [transform_root_datum, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact forall₂_congr fun b _ => by rw [← finite_scale_index.L.ad_mul_vec_eq_neg_swap a b]

theorem sub_transform_root_datum {U : RootCorootAxioms D.n} (hU : D.Sub U) : D.Sub (transform_root_datum D U) := by
  intro a ha a' ha'
  rw [mem_normalizer_iff_3] at ha ha' ⊢
  intro b hb
  rw [finite_scale_index.L.ad_mul_vec_eq_commutator, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact U.sub_mem (ha _ (ha' b hb)) (ha' _ (ha b hb))

theorem le_transform_root_datum {U : RootCorootAxioms D.n} (hU : D.Sub U) : U ≤ transform_root_datum D U := fun a ha =>
  (mem_normalizer_iff_3 D).2 fun b hb => hU a ha b hb

theorem mem_common_kernel_iff {U : RootCorootAxioms D.n} {c : complex_coordinate_condition D.n ℚ} : c ∈ D.exists_common_valuation_denominator U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ c = 0 := by
  simp [IsHypersurfacePresentation.exists_common_valuation_denominator, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem valuation_span_le_transform (U : RootCorootAxioms D.n) : D.exists_common_valuation_denominator U ≤ transform_root_datum D U := fun c hc => (mem_normalizer_iff_3 D).2 fun b hb => by
  rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap c b, (mem_common_kernel_iff D).1 hc b hb, neg_zero]; exact U.zero_mem

def root_coroot_data (t : complex_coordinate_condition D.n ℚ) : RootCorootAxioms D.n := LinearMap.ker (ad D.L ℚ t).mulVecLin

theorem mem_root_coroot_data_iff_ad_mul_vec_eq_zero {t w : complex_coordinate_condition D.n ℚ} : w ∈ root_coroot_data D t ↔ ad D.L ℚ t *ᵥ w = 0 := by
  simp [root_coroot_data, Matrix.mulVecLin_apply]

def transform_root_coroot (A : RootCorootAxioms D.n) : RootCorootAxioms D.n := A ⊓ ⨅ c ∈ A, LinearMap.ker (ad D.L ℚ c).mulVecLin

theorem mem_center_iff_1 {A : RootCorootAxioms D.n} {a : complex_coordinate_condition D.n ℚ} : a ∈ transform_root_coroot D A ↔ a ∈ A ∧ ∀ c ∈ A, ad D.L ℚ c *ᵥ a = 0 := by
  simp [transform_root_coroot, Submodule.mem_inf, Submodule.mem_iInf, Matrix.mulVecLin_apply]
end h_arg_1726

section h_arg_8751
variable {D : IsHypersurfacePresentation} (V : RootCorootAxioms D.n)

def polynomial_degree_cutoff_2 : ℕ := Module.finrank ℚ (complex_coordinate_condition D.n ℚ ⧸ V)
def quotient_coordinate_basis : Module.Basis (Fin (polynomial_degree_cutoff_2 V)) ℚ (complex_coordinate_condition D.n ℚ ⧸ V) := Module.finBasis ℚ _
def subspace_basis_vector (j : Fin (polynomial_degree_cutoff_2 V)) : complex_coordinate_condition D.n ℚ := Classical.choose (Submodule.Quotient.mk_surjective V (quotient_coordinate_basis V j))
theorem quotient_mk_basis_lift (j : Fin (polynomial_degree_cutoff_2 V)) : Submodule.Quotient.mk (subspace_basis_vector V j) = quotient_coordinate_basis V j :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective V (quotient_coordinate_basis V j))
def rational_coordinate_map_1 : complex_coordinate_condition D.n ℚ →ₗ[ℚ] (Fin (polynomial_degree_cutoff_2 V) → ℚ) := (quotient_coordinate_basis V).equivFun.toLinearMap ∘ₗ V.mkQ
def rational_coordinate_map : (Fin (polynomial_degree_cutoff_2 V) → ℚ) →ₗ[ℚ] complex_coordinate_condition D.n ℚ :=
  ∑ j, (LinearMap.proj j : (Fin (polynomial_degree_cutoff_2 V) → ℚ) →ₗ[ℚ] ℚ).smulRight (subspace_basis_vector V j)

theorem quotient_coordinates_eq_zero_iff {w : complex_coordinate_condition D.n ℚ} : rational_coordinate_map_1 V w = 0 ↔ w ∈ V := by
  simp only [rational_coordinate_map_1, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem coordinates_reconstruct (c : Fin (polynomial_degree_cutoff_2 V) → ℚ) : rational_coordinate_map_1 V (rational_coordinate_map V c) = c := by
  have : V.mkQ (rational_coordinate_map V c) = (quotient_coordinate_basis V).equivFun.symm c := by
    simp only [rational_coordinate_map, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, Submodule.mkQ_apply, quotient_mk_basis_lift, Module.Basis.equivFun_symm_apply]
  simp only [rational_coordinate_map_1, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, this,
    LinearEquiv.apply_symm_apply]

def rational_action_matrix (a : complex_coordinate_condition D.n ℚ) : Matrix (Fin (polynomial_degree_cutoff_2 V)) (Fin (polynomial_degree_cutoff_2 V)) ℚ :=
  LinearMap.toMatrix' (rational_coordinate_map_1 V) * ad D.L ℚ a * LinearMap.toMatrix' (rational_coordinate_map V)

theorem restricted_ad_mul_vec (a : complex_coordinate_condition D.n ℚ) (c : Fin (polynomial_degree_cutoff_2 V) → ℚ) :
    rational_action_matrix V a *ᵥ c = rational_coordinate_map_1 V (ad D.L ℚ a *ᵥ rational_coordinate_map V c) := by
  simp only [rational_action_matrix, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

theorem mem_of_ad_eq_zero (hS : D.Sub V) {t : complex_coordinate_condition D.n ℚ} (ht : t ∈ V) (h : (rational_action_matrix V t).det ≠ 0) {w : complex_coordinate_condition D.n ℚ}
    (hw : ad D.L ℚ t *ᵥ w = 0) : w ∈ V := by
  have wed_100 : w - rational_coordinate_map V (rational_coordinate_map_1 V w) ∈ V := (quotient_coordinates_eq_zero_iff V).1 (by rw [map_sub, coordinates_reconstruct, sub_self])
  have h1 : rational_action_matrix V t *ᵥ rational_coordinate_map_1 V w = 0 := by
    rw [restricted_ad_mul_vec, quotient_coordinates_eq_zero_iff]
    have e : ad D.L ℚ t *ᵥ rational_coordinate_map V (rational_coordinate_map_1 V w) = -(ad D.L ℚ t *ᵥ (w - rational_coordinate_map V (rational_coordinate_map_1 V w))) := by
      rw [Matrix.mulVec_sub, hw, zero_sub, neg_neg]
    rw [e]; exact V.neg_mem (hS t ht _ wed_100)
  exact (quotient_coordinates_eq_zero_iff V).1 (Matrix.eq_zero_of_mulVec_eq_zero h h1)

theorem quotient_ad_det_ne_zero {a : complex_coordinate_condition D.n ℚ} (hc : ∀ w, ad D.L ℚ a *ᵥ w ∈ V → w ∈ V) : (rational_action_matrix V a).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, h_loc_24499⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [restricted_ad_mul_vec, quotient_coordinates_eq_zero_iff] at h_loc_24499
  have := (quotient_coordinates_eq_zero_iff V).2 (hc _ h_loc_24499)
  rw [coordinates_reconstruct] at this
  exact hc0 this

def polynomial_ad_matrix : Matrix (Fin (polynomial_degree_cutoff_2 V)) (Fin (polynomial_degree_cutoff_2 V)) (MvPolynomial (Fin D.n) ℚ) :=
  Matrix.map (LinearMap.toMatrix' (rational_coordinate_map_1 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ) *
    ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ) *
    Matrix.map (LinearMap.toMatrix' (rational_coordinate_map V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ)

def rational_coordinate_polynomial : MvPolynomial (Fin D.n) ℚ := (polynomial_ad_matrix V).det

theorem eval_det_eq_det_restricted_ad (a : complex_coordinate_condition D.n ℚ) : MvPolynomial.eval a (rational_coordinate_polynomial V) = (rational_action_matrix V a).det := by
  have e1 : Matrix.map (Matrix.map (LinearMap.toMatrix' (rational_coordinate_map_1 V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (rational_coordinate_map_1 V) := by ext i j; simp
  have spe_100 : Matrix.map (Matrix.map (LinearMap.toMatrix' (rational_coordinate_map V)) (MvPolynomial.C : ℚ →+* MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = LinearMap.toMatrix' (rational_coordinate_map V) := by ext i j; simp
  have e2 : Matrix.map (ad D.L (MvPolynomial (Fin D.n) ℚ) (MvPolynomial.X : Fin D.n → MvPolynomial (Fin D.n) ℚ))
      (MvPolynomial.eval a) = ad D.L ℚ a := by
    ext i j; simp [ad, Matrix.sum_apply]
  rw [rational_coordinate_polynomial, RingHom.map_det, RingHom.mapMatrix_apply, polynomial_ad_matrix, Matrix.map_mul, Matrix.map_mul, e1, e2, spe_100]
  rfl
end h_arg_8751

section h_arg_498
variable {D : IsHypersurfacePresentation}

theorem eq_zero_of_orthogonal_to_subspace {V : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ homogeneous_system_of_integral_extension D.L)
    (h_loc_11731 : ∀ z ∈ derivation_residue_set V, ad D.L ℝ y *ᵥ z ∈ derivation_residue_set V) (e : complex_coordinate_condition D.n ℚ) (he : e ∈ V)
    (h : ∀ v ∈ V, e ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ v = 0) : e = 0 := by
  by_contra h0
  let φ : complex_coordinate_condition D.n ℝ →ₗ[ℝ] ℝ := Matrix.toBilin' (scaled_mul_mem_filtration D.L ℝ) (cartier_operator_of_perfect_field e)
  have hφ : ∀ z, φ z = cartier_operator_of_perfect_field e ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ z := fun z => Matrix.toBilin'_apply' _ _ _
  have exists_det_difference_representation : derivation_residue_set V ≤ LinearMap.ker φ := Submodule.span_le.2 (by
    rintro _ ⟨v, wed_100, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, rat_cast_bilinear_form, h v wed_100, Rat.cast_zero])
  have hz : cartier_operator_of_perfect_field e ∈ derivation_residue_set V := Submodule.subset_span ⟨e, he, rfl⟩
  have h2 := h_loc_11731 _ (h_loc_11731 _ hz)
  have hθ : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ cartier_operator_of_perfect_field e ∈ derivation_residue_set V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (derivation_residue_set V).add_mem hz ((derivation_residue_set V).smul_mem _ h2)
  have hpos := hy.2.dotProduct_mulVec_pos (rational_embedding_ne_zero h0)
  have h3 : φ ((1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ cartier_operator_of_perfect_field e) = 0 := exists_det_difference_representation hθ
  rw [hφ] at h3
  have hs : star (cartier_operator_of_perfect_field e) = cartier_operator_of_perfect_field e := star_trivial _
  rw [hs, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, h3, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem ad_preimage_mem_subspace {V : RootCorootAxioms D.n} (hS : D.Sub V) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ homogeneous_system_of_integral_extension D.L)
    (h_loc_11731 : ∀ z ∈ derivation_residue_set V, ad D.L ℝ y *ᵥ z ∈ derivation_residue_set V) {a : complex_coordinate_condition D.n ℚ} (ha : a ∈ V)
    (hz : ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ V) (w : complex_coordinate_condition D.n ℚ) (hw : ad D.L ℚ a *ᵥ w ∈ V) : w ∈ V := by
  let B : LinearMap.BilinForm ℚ (complex_coordinate_condition D.n ℚ) := Matrix.toBilin' (scaled_mul_mem_filtration D.L ℚ)
  have hB : ∀ u v, B u v = u ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ v := fun u v => Matrix.toBilin'_apply' _ u v
  have refl : B.IsRefl := fun u v h => by rw [hB] at h ⊢; rwa [finite_scale_index.L.scaled_pairing_comm]
  have h_loc_18434 : (B.restrict V).Nondegenerate := by
    refine ⟨fun x hx => Subtype.ext (eq_zero_of_orthogonal_to_subspace hy h_loc_11731 x x.2 fun v wed_100 => ?_),
      fun x hx => Subtype.ext (eq_zero_of_orthogonal_to_subspace hy h_loc_11731 x x.2 fun v wed_100 => ?_)⟩
    · have := hx ⟨v, wed_100⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      exact this
    · have := hx ⟨v, wed_100⟩
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hB] at this
      rw [finite_scale_index.L.scaled_pairing_comm]; exact this
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl h_loc_18434
  have hw' : w ∈ V ⊔ B.orthogonal V := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨v, wed_100, u, hu, rfl⟩ := Submodule.mem_sup.1 hw'
  have hu' : ∀ e ∈ V, e ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ u = 0 := fun e he => by
    rw [← hB]; exact (LinearMap.BilinForm.mem_orthogonal_iff).1 hu e he
  have h1 : ad D.L ℚ a *ᵥ u ∈ V := by
    have e : ad D.L ℚ a *ᵥ u = ad D.L ℚ a *ᵥ (v + u) - ad D.L ℚ a *ᵥ v := by
      rw [Matrix.mulVec_add, add_sub_cancel_left]
    rw [e]; exact V.sub_mem hw (hS a ha v wed_100)
  have h2 : ad D.L ℚ a *ᵥ u ∈ B.orthogonal V := (LinearMap.BilinForm.mem_orthogonal_iff).2 fun e he => by
    rw [hB]
    have := finite_scale_index.L.ad_skew_adjoint (L := D.L) a e u
    rw [hu' _ (hS a ha e he)] at this
    linarith
  have h3 : ad D.L ℚ a *ᵥ u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨h1, h2⟩
    exact (Submodule.mem_bot ℚ).1 this
  have h4 : u = 0 := by
    have := hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hz u h3, hu⟩
    exact (Submodule.mem_bot ℚ).1 this
  rw [h4, add_zero]; exact wed_100
end h_arg_498

theorem analytic_polynomial_criterion_17 : algebraic_ratio_approximation := by
  intro D U y hN h_loc_3178
  obtain ⟨h_loc_20036, hUS, hUy⟩ := hN
  obtain ⟨a₀, h_arg_8812, ha₀⟩ := h_loc_3178
  have h_le_3214 : D.Sub (transform_root_datum D U) := sub_transform_root_datum D hUS
  have hUV : U ≤ transform_root_datum D U := le_transform_root_datum D hUS
  have h_mem_2216 : ∀ k, rational_basis_coordinate_1 k y ∈ transform_root_datum D U := fun k => (mem_normalizer_iff_3 D).2 fun b hb => by
    rw [← coordinate_projection_adjoint]; exact coordinate_projection_mem (hUy b hb) k
  have hyV : y ∈ derivation_residue_set (transform_root_datum D U) := mem_residue_set_of_all_reductions h_mem_2216
  have h_mem_115 : ∀ a ∈ transform_root_datum D U, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field a ∈ derivation_residue_set (transform_root_datum D U) := fun a ha => mem_residue_set_of_all_reductions fun k => by
    rw [coordinate_projection_adjoint]; exact h_le_3214 _ (h_mem_2216 k) _ ha
  have h_loc_11731 : ∀ z ∈ derivation_residue_set (transform_root_datum D U), ad D.L ℝ y *ᵥ z ∈ derivation_residue_set (transform_root_datum D U) := fun z hz => by
    have : derivation_residue_set (transform_root_datum D U) ≤ (derivation_residue_set (transform_root_datum D U)).comap (ad D.L ℝ y).mulVecLin := Submodule.span_le.2 (by
      rintro _ ⟨v, wed_100, rfl⟩; exact h_mem_115 v wed_100)
    exact this hz
  have h_loc_19944 : D.lie_subspace_compatible (transform_root_datum D U) y := ⟨h_loc_20036, h_le_3214, h_mem_115⟩
  have h_mem_966 : y ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ h_loc_20036
  have h_mem_242 : a₀ ∈ transform_root_datum D U := hUV h_arg_8812
  have hz₀ : ∀ b, ad D.L ℚ a₀ *ᵥ b = 0 → b ∈ transform_root_datum D U := fun b hb =>
    sup_le hUV (valuation_span_le_transform D U) (ha₀ b hb)
  have dif_105 : (rational_action_matrix (transform_root_datum D U) a₀).det ≠ 0 := quotient_ad_det_ne_zero _ (ad_preimage_mem_subspace h_le_3214 h_mem_966 h_loc_11731 h_mem_242 hz₀)
  obtain ⟨B, hB⟩ := exists_finite_span_bound (transform_root_datum D U)
  obtain ⟨c, hc⟩ := finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation.exists_bounded_coordinate_translates D
  obtain ⟨t, x, h_arg_8518, h_loc_22109, h_loc_11712, -⟩ := hc (transform_root_datum D U) y B (rational_coordinate_polynomial (transform_root_datum D U)).totalDegree
    (rational_coordinate_polynomial (transform_root_datum D U)) h_loc_19944 hB le_rfl ⟨a₀, h_mem_242, by rw [eval_det_eq_det_restricted_ad]; exact dif_105⟩
  rw [eval_det_eq_det_restricted_ad] at h_loc_11712
  obtain ⟨htV, h_loc_22109⟩ := h_loc_22109
  have h_le_7473 : root_coroot_data D (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ≤ transform_root_datum D U := fun w hw =>
    mem_of_ad_eq_zero _ h_le_3214 htV h_loc_11712 ((mem_root_coroot_data_iff_ad_mul_vec_eq_zero D).1 hw)
  have h_mem_629 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ transform_root_coroot D (root_coroot_data D (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) := (mem_center_iff_1 D).2 ⟨(mem_root_coroot_data_iff_ad_mul_vec_eq_zero D).2 (finite_scale_index.L.ad_mul_vec_self_1 _),
    fun c hc => by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap c (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t), (mem_root_coroot_data_iff_ad_mul_vec_eq_zero D).1 hc, neg_zero]⟩
  have h_loc_21712 : x ∈ derivation_residue_set (transform_root_coroot D (root_coroot_data D (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))) := mem_residue_set_of_all_reductions fun k => (mem_center_iff_1 D).2
    ⟨(mem_root_coroot_data_iff_ad_mul_vec_eq_zero D).2 (by
      rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) (rational_basis_coordinate_1 k x), ← coordinate_projection_adjoint, h_loc_22109 _ htV (finite_scale_index.L.ad_mul_vec_self_1 _), coordinate_zero, neg_zero]),
    fun c hc => by
      rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap c (rational_basis_coordinate_1 k x), ← coordinate_projection_adjoint, h_loc_22109 c (h_le_7473 hc) (by
        rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap c (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t), (mem_root_coroot_data_iff_ad_mul_vec_eq_zero D).1 hc, neg_zero]), coordinate_zero, neg_zero]⟩
  obtain ⟨T, ⟨hZT, h_arg_6125, h_loc_9550⟩, hmax⟩ := (set_has_maximal_iff_noetherian (R := ℚ) (M := complex_coordinate_condition D.n ℚ)).2
    inferInstance {A : RootCorootAxioms D.n | transform_root_coroot D (root_coroot_data D (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) ≤ A ∧ A ≤ root_coroot_data D (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ∧
      ∀ a ∈ A, ∀ b ∈ A, ad D.L ℚ a *ᵥ b = 0}
    ⟨transform_root_coroot D (root_coroot_data D (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)), le_rfl, inf_le_left, fun a ha b hb => by
      rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap a b, ((mem_center_iff_1 D).1 ha).2 b ((mem_center_iff_1 D).1 hb).1, neg_zero]⟩
  have center_eq_comap_1 : D.exists_common_valuation_denominator T = T := by
    apply le_antisymm
    · intro c hc
      rw [mem_common_kernel_iff] at hc
      have h_mem_2372 : c ∈ root_coroot_data D (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) := (mem_root_coroot_data_iff_ad_mul_vec_eq_zero D).2 (hc _ (hZT h_mem_629))
      by_contra h_loc_6340
      refine hmax (T ⊔ Submodule.span ℚ {c}) ⟨le_sup_of_le_left hZT,
        sup_le h_arg_6125 ((Submodule.span_singleton_le_iff_mem _ _).2 h_mem_2372), ?_⟩
        (lt_of_le_of_ne le_sup_left fun h => h_loc_6340 (by
          rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)))
      intro a ha b hb
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hq
      obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hq'
      simp only [finite_scale_index.L.ad_add_3, finite_scale_index.L.ad_smul_of_comm_ring, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, h_loc_9550 p hp p' hp', hc p hp, finite_scale_index.L.ad_mul_vec_self_1, finite_scale_index.L.ad_mul_vec_eq_neg_swap c p', hc p' hp', neg_zero,
        smul_zero, add_zero]
    · intro a ha; rw [mem_common_kernel_iff]; exact fun x hx => h_loc_9550 x hx a ha
  refine ⟨transform_root_datum D U, x, T, ⟨h_loc_20036, h_le_3214, hyV⟩, fun a ha b hb => (mem_normalizer_iff_3 D).1 ha b hb, h_arg_8518,
    ⟨h_arg_8518.1, fun a ha b hb => by rw [h_loc_9550 a ha b hb]; exact T.zero_mem,
      Submodule.span_mono (Set.image_mono (f := cartier_operator_of_perfect_field) (SetLike.coe_subset_coe.2 hZT)) h_loc_21712⟩, center_eq_comap_1, h_arg_6125.trans h_le_7473⟩

end finite_scale_index.E7
