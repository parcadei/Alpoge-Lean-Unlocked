module
public import P.PolynomialCoefficientBound_M67012
public import P.MapEvalNestedMvPolynomial_M16609
public import P.AevalScaledAlgebraMapOfHomogeneous_M78791

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
open MvPolynomial AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open Fintype (card)
open scoped Matrix

namespace polynomial_coefficient_bound_3

theorem aeval_det_mul_eq_sum_update_row {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r))

def coefficient_partial_derivative (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)

omit [Fintype γ] in
theorem coeff_pderiv_coeffwise (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (coefficient_partial_derivative k f).coeff n = pderiv k (f.coeff n) := by
  simp only [coefficient_partial_derivative, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

theorem height_polynomial_bound_mono {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : height_polynomial_bound g f) : height_polynomial_bound g' f :=
  ⟨hf.1.trans hg, fun k => effective_form_bound_mono hg (hf.2 k)⟩

omit [Fintype γ] in
theorem transformed_polynomial_height_bound {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : height_polynomial_bound g f)
    (k : γ ⊕ Fin s) : height_polynomial_bound (2 * g) (coefficient_partial_derivative k f) := by
  refine ⟨?_, fun n => by rw [coeff_pderiv_coeffwise]; exact bounded_pderiv_3 (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [coeff_pderiv_coeffwise, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem bounded_sub_succ_1 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) :
    Bounded_1 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add_2 hP (bounded_neg hQ)

def auxiliary_variable_polynomial_transform (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (coefficient_partial_derivative k (𝒮.A l) * 𝒮.B - coefficient_partial_derivative k 𝒮.B * 𝒮.A l) -
    coefficient_partial_derivative k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)

def exists_common_polynomial_denominator {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) * eval_polynomial_mv_polynomial c t ϑ 𝒮.B * eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem common_denominator_nonzero {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular_1 c t ϑ)
    (l : σ ⊕ Fin r) : exists_common_polynomial_denominator 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, co_mul_vec_eq_map_of_real_mul_vec⟩ := hreg
  have h := div_ne_zero_iff.1 (co_mul_vec_eq_map_of_real_mul_vec l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW

omit [Fintype σ] [DecidableEq σ] in
theorem auxiliary_transform_quotient_bound {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular_1 c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ w l = (∑ k, w k * eval_polynomial_mv_polynomial c t ϑ (auxiliary_variable_polynomial_transform 𝒮 k l)) / exists_common_polynomial_denominator 𝒮 c t ϑ l := by
  obtain ⟨-, hW, co_mul_vec_eq_map_of_real_mul_vec⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (co_mul_vec_eq_map_of_real_mul_vec l)
  rw [regular_system_independence.evaluation_eq_sum_single, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [regular_system_independence.eval_polynomial_at_coordinate, auxiliary_variable_polynomial_transform, exists_common_polynomial_denominator, eval_polynomial_mv_polynomial, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    coefficient_partial_derivative] at hA hB hW ⊢
  field_simp
  ring

def ideal_height_bound_of_extension {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * eval_polynomial_mv_polynomial c t ϑ (auxiliary_variable_polynomial_transform 𝒮 (.inl k) (.inl i)))
    fun j => eval_polynomial_mv_polynomial c t ϑ (auxiliary_variable_polynomial_transform 𝒮 (.inr j) (.inl i))

omit [Fintype σ] [DecidableEq σ] in
theorem linear_substitution_inl {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.Regular_1 c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.extended_substitution c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (ideal_height_bound_of_extension 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / exists_common_polynomial_denominator 𝒮 c t ϑ (.inl i) := by
  rw [auxiliary_transform_quotient_bound 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, ideal_height_bound_of_extension, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem extended_substitution_span {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.Regular_1 c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.IntegralSubsetMonomials c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((ideal_height_bound_of_extension 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := common_denominator_nonzero 𝒮 hreg
  constructor
  · intro hlo_136
    choose y y' hy using fun i' => hlo_136 (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have h_loc_3178 : ideal_height_bound_of_extension 𝒮 c t ϑ z * R = Matrix.diagonal fun i => exists_common_polynomial_denominator 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [linear_substitution_inl 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (ideal_height_bound_of_extension 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have dif_105 : (ideal_height_bound_of_extension 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [h_loc_3178, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra szp_100
    push Not at szp_100
    apply dif_105
    rw [← Matrix.det_transpose, Matrix.transpose_mul, aeval_det_mul_eq_sum_update_row]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, szp_100 J, mul_zero]
  · rintro ⟨J, blo_104⟩ v
    set P := (ideal_height_bound_of_extension 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * exists_common_polynomial_denominator 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : ideal_height_bound_of_extension 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * exists_common_polynomial_denominator 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 blo_104), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [linear_substitution_inl 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]

def eval2_pderiv_sum_smul_map (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (auxiliary_variable_polynomial_transform 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (auxiliary_variable_polynomial_transform 𝒮 (.inr j) (.inl i)))

def minor_polynomial {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => eval2_pderiv_sum_smul_map 𝒮 n i (J j)).det

theorem eval_minor_eq_det_submatrix {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    eval_polynomial_mv_polynomial (Sum.elim c fun p => z p.1 p.2) t ϑ (minor_polynomial 𝒮 J) = ((ideal_height_bound_of_extension 𝒮 c t ϑ z).submatrix id J).det := by
  rw [minor_polynomial, DifferentialMatrixModel.PolynomialSubstitution_7.eval_nested_option_equiv_left_eq_aeval, AlgHom.map_det]
  congr 1
  ext i j
  have wed_100 : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [eval2_pderiv_sum_smul_map, ideal_height_bound_of_extension, aeval_rename, wed_100, DifferentialMatrixModel.PolynomialSubstitution_7.aeval_option_equiv_left_symm]

theorem height_polynomial_bound_rename {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : height_polynomial_bound g f) : height_polynomial_bound g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact bounded_rename_of_le (hf.2 k) e⟩

omit [Fintype σ] [DecidableEq σ] in
theorem standard_monomial_bound {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.Pol_100 ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : Bounded_1 (12 * g + 5) ((optionEquivLeft ℤ _).symm (auxiliary_variable_polynomial_transform 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have h_loc_8839 : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), height_polynomial_bound (2 * g) f →
      Bounded_1 (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    effective_form_bound_mono (by omega) (DifferentialMatrixModel.PolynomialSubstitution_7.bounded_option_equiv_symm_of_height hf)
  have h_loc_4118 := h_loc_8839 _ (DifferentialMatrixModel.PolynomialSubstitution_7.height_polynomial_bound_derivative hW)
  have h_le_1245 := h_loc_8839 _ (DifferentialMatrixModel.PolynomialSubstitution_7.height_polynomial_bound_derivative (hA l))
  have h_loc_15222 := h_loc_8839 _ (DifferentialMatrixModel.PolynomialSubstitution_7.height_polynomial_bound_derivative hB)
  have h_loc_1877 := h_loc_8839 _ (transformed_polynomial_height_bound hW k)
  have h_loc_24641 := h_loc_8839 _ (transformed_polynomial_height_bound (hA l) k)
  have h_loc_22556 := h_loc_8839 _ (transformed_polynomial_height_bound hB k)
  have hA' := h_loc_8839 _ (height_polynomial_bound_mono (by omega) (hA l))
  have hB' := h_loc_8839 _ (height_polynomial_bound_mono (by omega) hB)
  rw [auxiliary_variable_polynomial_transform]
  simp only [map_sub, map_mul]
  exact effective_form_bound_mono (by omega) (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add h_loc_4118 (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add h_loc_24641 hB') (mv_polynomial_mul_bounded_add h_loc_22556 hA')))
    (mv_polynomial_mul_bounded_add h_loc_1877 (bounded_sub_succ_1 (mv_polynomial_mul_bounded_add h_le_1245 hB') (mv_polynomial_mul_bounded_add h_loc_15222 hA'))))

theorem minor_polynomial_height_bound {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.Pol_100 ρ g)
    (J : σ → Fin n ⊕ Fin s) : height_polynomial_bound (card σ * (13 * g + 6 + card σ)) (minor_polynomial 𝒮 J) := by
  refine height_bound_option_equiv_left_1 (bounded_det_2 _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine effective_form_bound_mono ?_ (bounded_sum_of_card_le_pow_two Finset.univ _ fun k _ =>
      mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (bounded_rename_of_le (standard_monomial_bound 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact effective_form_bound_mono (by omega) (bounded_rename_of_le (standard_monomial_bound 𝒮 hsize _ _) _)

def specialise_1 {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))

omit [Fintype γ] in
theorem eval_nested_polynomial_substitution {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (eval_nested_mv_polynomial c t).comp (specialise_1 z) = eval_nested_mv_polynomial (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [specialise_1, eval_nested_mv_polynomial]) fun i => ?_
  rcases i with (k | p) | j <;> simp [specialise_1, eval_nested_mv_polynomial]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _

omit [Fintype γ] in
theorem nested_eval_rename {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = eval_polynomial_mv_polynomial c t Θ W := by
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [eval_nested_mv_polynomial]) fun i => ?_
  rcases i with k | j <;> simp [eval_nested_mv_polynomial]

omit [Fintype γ] in
theorem nested_relation_of_presentation {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (stable_subspace_of_commuting_span : ParametricPolynomialPresentation.nested_polynomial_relation c t Θ W) :
    ParametricPolynomialPresentation.nested_polynomial_relation (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf scaled_root_bound k
  have hcomp := eval_nested_polynomial_substitution z c t
  have h1 := stable_subspace_of_commuting_span (f.map (specialise_1 z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [eval_polynomial_mv_polynomial, Polynomial.eval₂_map, hcomp]; exact scaled_root_bound) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1

theorem monic_relation_of_independence {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (scaled_root_bound : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T Θ W = 0)
    (stable_subspace_of_commuting_span : ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {h_loc_18741 : E}
    (h_loc_19809 : eval_polynomial_mv_polynomial (algebraMap ℚ E ∘ c) t₀ h_loc_18741 W = 0) (hf₀ : eval_polynomial_mv_polynomial (algebraMap ℚ E ∘ c) t₀ h_loc_18741 f ≠ 0) :
    eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have height_ratio_le := Polynomial.modByMonic_add_div f W
  have hR : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T Θ (f %ₘ W) = 0 := by
    have h1 := congrArg (eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ c) T Θ) height_ratio_le
    simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 scaled_root_bound hf ⊢
    rw [scaled_root_bound, hf, zero_mul, add_zero] at h1
    exact h1
  have h_exists_135 : graded_configuration_bound (ParametricPolynomialPresentation.witt_constraint_polynomials c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have h_loc_16179 : ∀ k, eval_nested_mv_polynomial (algebraMap ℚ E ∘ c) t₀ ((f %ₘ W).coeff k) = 0 := fun k =>
    DifferentialMatrixModel.PolynomialSubstitution_7.nested_eval_transfer c T hT _ t₀ h_exists_135
      (stable_subspace_of_commuting_span _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : eval_polynomial_mv_polynomial (algebraMap ℚ E ∘ c) t₀ h_loc_18741 (f %ₘ W) = 0 := by
    unfold eval_polynomial_mv_polynomial
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [h_loc_16179 k, zero_mul]
  apply hf₀
  have h2 := congrArg (eval_polynomial_mv_polynomial (algebraMap ℚ E ∘ c) t₀ h_loc_18741) height_ratio_le
  simp only [eval_polynomial_mv_polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 h_loc_19809 hRE ⊢
  rw [← h2, hRE, h_loc_19809, zero_mul, add_zero]

theorem degree_expression_le_power_growth_bound {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ power_growth_bound a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have h_loc_102 : (a + g + 2) ^ 9 ≤ power_growth_bound a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ power_growth_bound a g := hsplit ▸ h_loc_102

theorem iterate_le_size_add_mul {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have homogeneous_component_eq_self_1 : ∀ b, b ≤ G b := fun b => by
    have := DifferentialMatrixModel.PolynomialSubstitution_7.le_majorant_of_le_pow_1 hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((homogeneous_component_eq_self_1 g).trans (homogeneous_component_eq_self_1 (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm

end polynomial_coefficient_bound_3

open polynomial_coefficient_bound_3 in
theorem polynomial_size_estimate : coefficient_bound_of_iterated_growth := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT scaled_root_bound stable_subspace_of_commuting_span E _ _ z t₀ h_loc_18741 h hz
    h_arg_1361 h_loc_16935
  set differential_coefficient_eval : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_loc_16318
  have is_unit_of_matrix_base_change : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ differential_coefficient_eval =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [h_loc_16318, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, blo_104⟩ := (extended_substitution_span 𝒮 h_arg_1361 _).1 h_loc_16935
  have hE : eval_polynomial_mv_polynomial (algebraMap ℚ E ∘ differential_coefficient_eval) t₀ h_loc_18741 (minor_polynomial 𝒮 J) ≠ 0 := by
    rw [is_unit_of_matrix_base_change E]
    exact (eval_minor_eq_det_submatrix 𝒮 _ (fun b k => (z b k : E)) t₀ h_loc_18741 J).trans_ne blo_104
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_loc_22224 : eval_polynomial_mv_polynomial (algebraMap ℚ K ∘ differential_coefficient_eval) T Θ W' = 0 := by
    rw [is_unit_of_matrix_base_change K, nested_eval_rename]
    exact scaled_root_bound
  have h_loc_20277 : ParametricPolynomialPresentation.nested_polynomial_relation (algebraMap ℚ K ∘ differential_coefficient_eval) T Θ W' := by
    rw [is_unit_of_matrix_base_change K]
    exact nested_relation_of_presentation z 𝒮.monic stable_subspace_of_commuting_span
  have h_le_3977 : eval_polynomial_mv_polynomial (algebraMap ℚ E ∘ differential_coefficient_eval) t₀ h_loc_18741 W' = 0 := by
    rw [is_unit_of_matrix_base_change E, nested_eval_rename]
    exact h_arg_1361.1
  have hK := monic_relation_of_independence differential_coefficient_eval (minor_polynomial 𝒮 J) (𝒮.monic.map _) hT h_loc_22224 h_loc_20277 h_le_3977 hE
  have h_le_3110 := degree_expression_le_power_growth_bound (g := g) (show card σ ≤ a by omega)
  have h_le_422 := hG.2 g
  have hγ := hsize.1
  have h_le_1562 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have h_le_6269 : height_polynomial_bound (G g) W' := height_polynomial_bound_mono (by nlinarith) (height_polynomial_bound_rename _ hsize.2.1)
  have hfb : height_polynomial_bound (G g) (minor_polynomial 𝒮 J) := height_polynomial_bound_mono (by omega) (minor_polynomial_height_bound 𝒮 hsize J)
  have h_le_7456 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (differential_coefficient_eval k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have h_le_3994 : eval_polynomial_mv_polynomial differential_coefficient_eval t ϑ W' = 0 := by
    rw [h_loc_16318, nested_eval_rename]
    exact hreg.1
  rcases hnorm _ s (G g) W' (minor_polynomial 𝒮 J) differential_coefficient_eval (H + |h|) K T Θ t ϑ h_le_1562 (𝒮.monic.map _) h_le_6269 hfb h_le_7456 hc' hT h_loc_22224
    h_loc_20277 hK h_le_3994 with hrel | eva_108
  · left
    obtain ⟨P, hP, exists_weighted_homogeneous_monic_relation, h_loc_16179, exi_115⟩ := hrel
    have exists_strip_exp_power := iterate_le_size_add_mul hG g
    refine ⟨P, hP, exists_weighted_homogeneous_monic_relation.trans exists_strip_exp_power, fun α => (h_loc_16179 α).trans ?_, exi_115⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast exists_strip_exp_power) (by linarith)
  · right
    exact (extended_substitution_span 𝒮 hreg _).2 ⟨J, (eval_minor_eq_det_submatrix 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne eva_108⟩

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages
