import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830
import P.UniformBoundSelfAdjointIntegralMatrix_M10432

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix

theorem exists_transpose_mul_self_of_pos_semidef {j : ℕ} (T : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosSemidef) :
    ∃ F : Matrix (Fin j) (Fin j) ℝ, Fᵀ * F = T := by
  classical
  have hspec := hT.1.spectral_theorem
  set U : Matrix (Fin j) (Fin j) ℝ := (hT.1.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  set Dg : Matrix (Fin j) (Fin j) ℝ := diagonal (fun i => √(hT.1.eigenvalues i)) with h_loc_2606
  have hst : (star U)ᵀ = U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have h_loc_1639 : Dg * Dg = diagonal (RCLike.ofReal ∘ hT.1.eigenvalues) := by
    rw [h_loc_2606, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hT.eigenvalues_nonneg i)]
  refine ⟨Dg * star U, ?_⟩
  conv_rhs => rw [hspec]
  rw [Unitary.conjStarAlgAut_apply, transpose_mul, hst, h_loc_2606, diagonal_transpose, ← h_loc_2606]
  rw [← h_loc_1639]
  simp only [Matrix.mul_assoc]
  rfl

theorem one_le_det_one_add {j : ℕ} (W : Matrix (Fin j) (Fin j) ℝ) (hW : W.PosSemidef) :
    1 ≤ (1 + W).det ∧ ((1 + W).det ≤ 1 → W = 0) := by
  classical
  have hH : (1 + W).IsHermitian := (PosSemidef.one.add hW).isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin j) (Fin j) ℝ := (hH.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  have h_loc_12483 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set L : Fin j → ℝ := hH.eigenvalues with hL
  have hD : star U * (1 + W) * U = diagonal (RCLike.ofReal ∘ L) := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [h_loc_12483, Matrix.mul_one, ← Matrix.mul_assoc, h_loc_12483, Matrix.one_mul]
  have h_loc_2549 : star U * W * U = diagonal (RCLike.ofReal ∘ L) - 1 := by
    rw [← hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h_loc_12483]
    abel
  have h_loc_19974 : (diagonal (RCLike.ofReal ∘ L) - 1 : Matrix (Fin j) (Fin j) ℝ).PosSemidef := by
    rw [← h_loc_2549]
    have h1 := hW.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] at h1
  have h_loc_6471 : ∀ i, 1 ≤ L i := fun i => by
    have h1 := h_loc_19974.diag_nonneg (i := i)
    simp [diagonal, one_apply] at h1
    linarith
  have dif_105 : (1 + W).det = ∏ i, L i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [hL]
  constructor
  · rw [dif_105]
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i, L i := by
        first
        | exact Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => h_loc_6471 i)
        | (gcongr with i _; exact h_loc_6471 i)
  · intro hle
    rw [dif_105] at hle
    have szp_100 : ∀ i, L i = 1 := by
      intro i
      have h1 : L i * ∏ k ∈ Finset.univ.erase i, L k = ∏ k, L k := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase i, L k := by
        calc (1 : ℝ) = ∏ _k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
          _ ≤ ∏ k ∈ Finset.univ.erase i, L k := by
            first
            | exact Finset.prod_le_prod₀ (fun k _ => zero_le_one) (fun k _ => h_loc_6471 k)
            | (gcongr with k _; exact h_loc_6471 k)
      have h3 := h_loc_6471 i
      nlinarith
    have hdiag : diagonal (RCLike.ofReal ∘ L) = (1 : Matrix (Fin j) (Fin j) ℝ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [szp_100 i]
    have h0 : star U * W * U = 0 := by rw [h_loc_2549, hdiag, sub_self]
    calc W = U * (star U * W * U) * star U := by
          simp only [Matrix.mul_assoc]
          rw [hUU', Matrix.mul_one, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

theorem det_add_pos_semidef_rigidity {j : ℕ} (T Z : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosDef) (int_109 : Z.PosSemidef) :
    T.det ≤ (T + Z).det ∧ ((T + Z).det ≤ T.det → Z = 0) := by
  classical
  obtain ⟨F, hF⟩ := exists_transpose_mul_self_of_pos_semidef T hT.posSemidef
  have h_loc_18580 : 0 < T.det := hT.det_pos
  have h_ne_zero_1208 : F.det ≠ 0 := by
    intro h
    have h1 : T.det = 0 := by rw [← hF, det_mul, det_transpose, h, mul_zero]
    linarith
  have h_mem_1520 : IsUnit F.det := isUnit_iff_ne_zero.2 h_ne_zero_1208
  have hW : ((F⁻¹)ᵀ * Z * F⁻¹).PosSemidef := by
    have h1 := int_109.conjTranspose_mul_mul_same F⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hZ' : Z = Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [show Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F = (Fᵀ * (F⁻¹)ᵀ) * Z * (F⁻¹ * F) by simp only [Matrix.mul_assoc]]
    rw [← transpose_mul, Matrix.nonsing_inv_mul _ h_mem_1520, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h_le_5885 : T + Z = Fᵀ * (1 + (F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hF, ← hZ']
  have dif_105 : (T + Z).det = T.det * (1 + (F⁻¹)ᵀ * Z * F⁻¹).det := by
    rw [h_le_5885, det_mul, det_mul, ← hF, det_mul, det_transpose]
    ring
  obtain ⟨h1, h2⟩ := one_le_det_one_add _ hW
  constructor
  · rw [dif_105]
    nlinarith
  · intro hle
    rw [dif_105] at hle
    have h3 : (1 + (F⁻¹)ᵀ * Z * F⁻¹).det ≤ 1 := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      nlinarith
    rw [hZ', h2 h3, Matrix.mul_zero, Matrix.zero_mul]


theorem det_mono_of_pos_semidef_sub {j : ℕ} {A C : Matrix (Fin j) (Fin j) ℝ} (hA : A.PosDef) (h : (C - A).PosSemidef) :
    A.det ≤ C.det := by
  have h1 := (det_add_pos_semidef_rigidity A (C - A) hA h).1
  rwa [add_sub_cancel] at h1

theorem differential_height_mono {n : ℕ} {c c' : ℝ} (hc' : 0 ≤ c') (hcc : c' ≤ c) {M : transform_compatible n ℝ} {χ : Fin n → ℝ}
    (h : SiegelGeometry.DifferentialHeightData c M χ) : SiegelGeometry.DifferentialHeightData c' M χ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i j => le_trans (mul_le_mul_of_nonneg_right hcc (abs_nonneg _)) (h3 i j), fun m => ?_⟩
  have hs : 0 ≤ ∑ i, χ i * m i ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (h2 i).le (sq_nonneg _))
  exact le_trans (mul_le_mul_of_nonneg_right hcc hs) (h4 m)

theorem diagonal_quadratic_expansion {n : ℕ} (χ : Fin n → ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (diagonal χ *ᵥ x) = ∑ i, χ i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl (fun i _ => by ring)

theorem pos_semidef_sub_scaled_diagonal {n : ℕ} {c : ℝ} {M : transform_compatible n ℝ} {χ : Fin n → ℝ} (h : SiegelGeometry.DifferentialHeightData c M χ) :
    (M - c • diagonal χ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · have hs : Mᵀ = M := h.1
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, diagonal_transpose, hs]
  · have h4 := h.2.2.2 x
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, diagonal_quadratic_expansion, smul_eq_mul]
    linarith

theorem principal_submatrix_difference_pos_semidef {n : ℕ} {c : ℝ} (hc : 0 < c) {M : transform_compatible n ℝ} {χ : Fin n → ℝ} (h : SiegelGeometry.DifferentialHeightData c M χ) {j : ℕ}
    (hj : j ≤ n) :
    (((j : ℝ) / c) • diagonal (χ ∘ Fin.castLE hj) - M.submatrix (Fin.castLE hj) (Fin.castLE hj)).PosSemidef := by
  have hs : Mᵀ = M := h.1
  have hsym : ∀ a b, M a b = M b a := fun a b => by rw [← transpose_apply M b a, hs]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, diagonal_transpose]
    congr 1
    ext a b
    simp [hsym]
  · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, diagonal_quadratic_expansion, smul_eq_mul]
    have key : ∀ a b : Fin j, x a * (M (Fin.castLE hj a) (Fin.castLE hj b) * x b) ≤
        (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
      intro a b
      have e1 := h.2.2.1 (Fin.castLE hj a) (Fin.castLE hj b)
      have e2 := h.2.2.1 (Fin.castLE hj b) (Fin.castLE hj a)
      rw [hsym (Fin.castLE hj b)] at e2
      set m := M (Fin.castLE hj a) (Fin.castLE hj b)
      have h1 : x a * (m * x b) ≤ |m| * ((x a ^ 2 + x b ^ 2) / 2) := by
        have h2 : x a * (m * x b) ≤ |m| * |x a * x b| := by
          calc x a * (m * x b) = m * (x a * x b) := by ring
            _ ≤ |m * (x a * x b)| := le_abs_self _
            _ = |m| * |x a * x b| := abs_mul _ _
        have h3 : |x a * x b| ≤ (x a ^ 2 + x b ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|x a| - |x b|), sq_abs (x a), sq_abs (x b)]
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      have h4 : |m| * ((x a ^ 2 + x b ^ 2) / 2) ≤ (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (x a), sq_nonneg (x b), mul_le_mul_of_nonneg_right e1 (sq_nonneg (x a)),
          mul_le_mul_of_nonneg_right e2 (sq_nonneg (x b))]
      exact h1.trans h4
    have hsum : x ⬝ᵥ (M.submatrix (Fin.castLE hj) (Fin.castLE hj) *ᵥ x) ≤
        ∑ a : Fin j, ∑ b : Fin j, (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
      simp only [dotProduct, mulVec, submatrix_apply, Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => key a b))
    have com_102 : ∑ a : Fin j, ∑ b : Fin j, (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) =
        (j : ℝ) / c * ∑ i, (χ ∘ Fin.castLE hj) i * x i ^ 2 := by
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Function.comp]
      simp only [← Finset.mul_sum, ← Finset.sum_div]
      field_simp
      ring
    linarith

theorem le_apply_of_strict_mono_fin {j n : ℕ} {s : Fin j → Fin n} (hs : StrictMono s) (k : Fin j) : (k : ℕ) ≤ s k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h1 : s ⟨m, by omega⟩ < s ⟨m + 1, hk⟩ := hs (by simp [Fin.lt_def])
    have h2 := ih (by omega)
    rw [Fin.lt_def] at h1
    simp only at h2 ⊢
    omega

theorem initial_product_le_selected_product {j n : ℕ} (hj : j ≤ n) {χ : Fin n → ℝ} (hχ : Monotone χ) (hpos : ∀ i, 0 < χ i)
    {s : Fin j → Fin n} (hs : StrictMono s) : ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) := by
  refine Finset.prod_le_prod₀ (fun k _ => (hpos _).le) (fun k _ => hχ (Fin.le_def.2 ?_))
  simpa [Fin.coe_castLE] using le_apply_of_strict_mono_fin hs k

theorem strict_mono_index_gap {j n : ℕ} {s : Fin j → Fin n} (hs : StrictMono s) :
    ∀ (d a : ℕ) (ha : a + d < j), (s ⟨a, by omega⟩ : ℕ) + d ≤ s ⟨a + d, ha⟩ := by
  intro d
  induction d with
  | zero => intro a ha; simp
  | succ d ih =>
    intro a ha
    have h1 := ih a (by omega)
    have h2 : s ⟨a + d, by omega⟩ < s ⟨a + (d + 1), ha⟩ := hs (by rw [Fin.lt_def]; simp only; omega)
    rw [Fin.lt_def] at h2
    omega

theorem weighted_product_gap_bound {j n : ℕ} (hj : j ≤ n) {χ : Fin n → ℝ} (hχ : Monotone χ) (hpos : ∀ i, 0 < χ i)
    {s : Fin j → Fin n} (hs : StrictMono s) (eva_108 : s ≠ Fin.castLE hj) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → g * χ i ≤ χ i') :
    g * ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) := by
  classical
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      exact absurd (funext (fun k => k.elim0)) eva_108
    · exact h
  set last : Fin j := ⟨j - 1, by omega⟩ with h_arg_5832
  have hlast : j ≤ (s last : ℕ) := by
    by_contra hc
    push_neg at hc
    apply eva_108
    funext k
    apply Fin.ext
    simp only [Fin.coe_castLE]
    have h1 := le_apply_of_strict_mono_fin hs k
    have h2 := strict_mono_index_gap hs (j - 1 - k) k (by omega)
    have h3 : (⟨(k : ℕ) + (j - 1 - k), by omega⟩ : Fin j) = last := by
      apply Fin.ext; simp only [h_arg_5832]; omega
    have h4 : (⟨(k : ℕ), by omega⟩ : Fin j) = k := rfl
    rw [h3, h4] at h2
    omega
  have hP1 : ∏ k ∈ Finset.univ.erase last, χ (Fin.castLE hj k) ≤ ∏ k ∈ Finset.univ.erase last, χ (s k) :=
    Finset.prod_le_prod₀ (fun k _ => (hpos _).le)
      (fun k _ => hχ (Fin.le_def.2 (by simpa [Fin.coe_castLE] using le_apply_of_strict_mono_fin hs k)))
  have hg1 : g * χ (Fin.castLE hj last) ≤ χ (s last) :=
    hg _ _ (by simp only [h_arg_5832, Fin.coe_castLE]; omega) hlast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last), ← Finset.mul_prod_erase _ (fun k => χ (s k))
    (Finset.mem_univ last), ← mul_assoc]
  exact mul_le_mul hg1 hP1 (Finset.prod_nonneg (fun k _ => (hpos _).le)) (hpos _).le

theorem exists_sorted_minor_same_range {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (τ : Fin j → Fin n) (hτ : Function.Injective τ)
    (hd : (B.submatrix τ id).det ≠ 0) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ Set.range s = Set.range τ ∧ (B.submatrix s id).det ≠ 0 := by
  refine ⟨τ ∘ Tuple.sort τ, ?_, ?_, ?_⟩
  · exact (Tuple.monotone_sort τ).strictMono_of_injective (hτ.comp (Tuple.sort τ).injective)
  · exact (Tuple.sort τ).surjective.range_comp τ
  · have h1 : B.submatrix (τ ∘ Tuple.sort τ) id = (B.submatrix τ id).submatrix (Tuple.sort τ) id := by
      ext a b; rfl
    rw [h1, det_permute]
    exact mul_ne_zero (Units.ne_zero _) hd

theorem exists_increasing_nonzero_minor {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ)
    (hB : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set monodromy_comparison_condition := B.map (Int.cast : ℤ → ℝ) with h_subset_119
  have hrank : monodromy_comparison_condition.rank = j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker monodromy_comparison_condition.mulVecLin
    have hk : LinearMap.ker monodromy_comparison_condition.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 hB
    rw [hk, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  have hlo_136 : Submodule.span ℝ (Set.range monodromy_comparison_condition.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨b, h_loc_20547, h_loc_21399, h_loc_3763⟩ := exists_linearIndependent ℝ (Set.range monodromy_comparison_condition.row)
  rw [hlo_136] at h_loc_21399
  have bas := Module.Basis.mk h_loc_3763 (by rw [Subtype.range_coe, h_loc_21399])
  have hfin : b.Finite := (Set.finite_range _).subset h_loc_20547
  haveI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = j := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : Fin j ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ k : Fin j, ∃ i, monodromy_comparison_condition i = (e k).1 := fun k => h_loc_20547 (e k).2
  choose τ hτ using hex
  have h_inj_106 : Function.Injective τ := by
    intro a a' h
    apply e.injective
    apply Subtype.ext
    rw [← hτ a, ← hτ a', h]
  have hli : LinearIndependent ℝ (monodromy_comparison_condition.submatrix τ id).row := by
    have h1 : (monodromy_comparison_condition.submatrix τ id).row = (fun v : b => (v : Fin j → ℝ)) ∘ e := by
      funext k
      simp only [Function.comp]
      rw [← hτ k]
      rfl
    rw [h1]
    exact h_loc_3763.comp e e.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have h_ne_zero_1200 : (monodromy_comparison_condition.submatrix τ id).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  have dif_105 : (B.submatrix τ id).det ≠ 0 := by
    intro h0
    apply h_ne_zero_1200
    have h2 : ((B.submatrix τ id).det : ℝ) = (monodromy_comparison_condition.submatrix τ id).det := by
      rw [h_subset_119]
      exact RingHom.map_det (Int.castRingHom ℝ) _
    rw [← h2, h0, Int.cast_zero]
  obtain ⟨s, hs, -, module_condition_of_valuation_and_aut⟩ := exists_sorted_minor_same_range B τ h_inj_106 dif_105
  exact ⟨s, hs, module_condition_of_valuation_and_aut⟩

theorem minor_product_le_gram_det {n j : ℕ} (χ : Fin n → ℝ) (hpos : ∀ i, 0 < χ i) (B : Matrix (Fin n) (Fin j) ℤ)
    (s : Fin j → Fin n) (hs : Function.Injective s) (dif_105 : (B.submatrix s id).det ≠ 0) :
    ∏ k, χ (s k) ≤ ((B.map (Int.cast : ℤ → ℝ))ᵀ * diagonal χ * B.map Int.cast).det := by
  classical
  set monodromy_comparison_condition := B.map (Int.cast : ℤ → ℝ) with h_subset_119
  set AnalyticParametrization := monodromy_comparison_condition.submatrix s id with hBs
  have h_loc_11091 : AnalyticParametrization.det = ((B.submatrix s id).det : ℝ) := by
    rw [hBs, h_subset_119]
    exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
  have h_ne_zero_574 : AnalyticParametrization.det ≠ 0 := by rw [h_loc_11091]; exact_mod_cast dif_105
  have hsq : (1 : ℝ) ≤ AnalyticParametrization.det ^ 2 := by
    rw [h_loc_11091]
    have h1 : (1 : ℤ) ≤ |(B.submatrix s id).det| := Int.one_le_abs dif_105
    have h2 : (1 : ℝ) ≤ |((B.submatrix s id).det : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs ((B.submatrix s id).det : ℝ), abs_nonneg ((B.submatrix s id).det : ℝ)]
  set w : Fin n → ℝ := fun i => if i ∈ Finset.univ.image s then χ i else 0 with hw
  have h1 : monodromy_comparison_conditionᵀ * diagonal w * monodromy_comparison_condition = AnalyticParametrizationᵀ * diagonal (χ ∘ s) * AnalyticParametrization := by
    ext a b
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, transpose_apply, hBs, submatrix_apply, id, Function.comp]
    calc ∑ i, monodromy_comparison_condition i a * w i * monodromy_comparison_condition i b = ∑ i, (if i ∈ Finset.univ.image s then monodromy_comparison_condition i a * χ i * monodromy_comparison_condition i b else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : i ∈ Finset.univ.image s <;> simp only [hw, hi, if_true, if_false] <;> ring
      _ = ∑ i ∈ Finset.univ.image s, monodromy_comparison_condition i a * χ i * monodromy_comparison_condition i b := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ k, monodromy_comparison_condition (s k) a * χ (s k) * monodromy_comparison_condition (s k) b := Finset.sum_image (fun x _ y _ h => hs h)
  have hsplit : monodromy_comparison_conditionᵀ * diagonal χ * monodromy_comparison_condition = AnalyticParametrizationᵀ * diagonal (χ ∘ s) * AnalyticParametrization + monodromy_comparison_conditionᵀ * diagonal (χ - w) * monodromy_comparison_condition := by
    rw [← h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 3
    funext i
    simp
  have h_loc_19974 : (monodromy_comparison_conditionᵀ * diagonal (χ - w) * monodromy_comparison_condition).PosSemidef := by
    have hd : (diagonal (χ - w)).PosSemidef := by
      refine PosSemidef.diagonal (fun i => ?_)
      simp only [Pi.sub_apply, hw, Pi.zero_apply]
      split_ifs <;> linarith [hpos i]
    have h2 := hd.conjTranspose_mul_mul_same monodromy_comparison_condition
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  have hA : (AnalyticParametrizationᵀ * diagonal (χ ∘ s) * AnalyticParametrization).PosDef := by
    have hd : (diagonal (χ ∘ s)).PosDef := Matrix.posDef_diagonal_iff.2 (fun i => hpos _)
    have hinj : Function.Injective AnalyticParametrization.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h_ne_zero_574))
    have h2 := hd.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  have hmono := det_mono_of_pos_semidef_sub (C := monodromy_comparison_conditionᵀ * diagonal χ * monodromy_comparison_condition) hA (by rw [hsplit, add_sub_cancel_left]; exact h_loc_19974)
  have h_ne_zero_323 : (AnalyticParametrizationᵀ * diagonal (χ ∘ s) * AnalyticParametrization).det = AnalyticParametrization.det ^ 2 * ∏ k, χ (s k) := by
    rw [det_mul, det_mul, det_transpose, det_diagonal]
    simp only [Function.comp]
    ring
  have height_bound_prod : 0 ≤ ∏ k, χ (s k) := Finset.prod_nonneg (fun k _ => (hpos _).le)
  calc ∏ k, χ (s k) ≤ AnalyticParametrization.det ^ 2 * ∏ k, χ (s k) := le_mul_of_one_le_left height_bound_prod hsq
    _ = _ := h_ne_zero_323.symm
    _ ≤ _ := hmono

theorem exists_noninitial_nonzero_minor {n j : ℕ} (hj : j ≤ n) (B : Matrix (Fin n) (Fin j) ℤ)
    (hK : (B.submatrix (Fin.castLE hj) id).det ≠ 0) (r : Fin n) (hr : j ≤ (r : ℕ)) (height_bihomogeneous_le : B r ≠ 0) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ s ≠ Fin.castLE hj ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set K : Matrix (Fin j) (Fin j) ℝ := (B.submatrix (Fin.castLE hj) id).map (Int.cast : ℤ → ℝ) with h_loc_10744
  have h_ne_zero_118 : K.det ≠ 0 := by
    have h1 : K.det = ((B.submatrix (Fin.castLE hj) id).det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact_mod_cast hK
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.2 h_ne_zero_118
  set ℓ : Fin j → ℝ := fun b => (B r b : ℝ) with h_arg_12439
  set lam : Fin j → ℝ := ℓ ᵥ* K⁻¹ with h_arg_12279
  have hℓ : lam ᵥ* K = ℓ := by rw [h_arg_12279, vecMul_vecMul, nonsing_inv_mul _ hKu, vecMul_one]
  have homogeneous_pred : lam ≠ 0 := by
    intro h0
    apply height_bihomogeneous_le
    funext b
    have h1 := congrFun hℓ b
    rw [h0, zero_vecMul] at h1
    have h2 : ((B r b : ℤ) : ℝ) = 0 := h1.symm
    exact_mod_cast h2
  obtain ⟨k, hk⟩ : ∃ k, lam k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact homogeneous_pred (funext hc)
  set τ : Fin j → Fin n := Function.update (Fin.castLE hj) k r with h_arg_5288
  have h_loc_5431 : ∀ i : Fin j, Fin.castLE hj i ≠ r := fun i h => by
    have h1 := i.2
    rw [← h, Fin.coe_castLE] at hr
    omega
  have h_inj_106 : Function.Injective τ := by
    intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · rw [h_arg_5288, ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (h_loc_5431 b)
    · rw [h_arg_5288, hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (h_loc_5431 a)
    · rw [h_arg_5288, Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact Fin.castLE_injective hj hab
  have hsub : (B.submatrix τ id).map (Int.cast : ℤ → ℝ) = K.updateRow k ℓ := by
    ext a b
    by_cases ha : a = k
    · subst ha
      simp [h_arg_5288, h_arg_12439, updateRow_self]
    · simp [h_arg_5288, h_loc_10744, ha, updateRow_ne ha]
  have dif_105 : (K.updateRow k ℓ).det = lam k * K.det := by
    have h1 : ℓ = ∑ i, lam i • K i := by
      funext b
      rw [← hℓ]
      simp [vecMul, dotProduct, Finset.sum_apply]
    rw [h1, det_updateRow_sum, smul_eq_mul]
  have h_loc_1115 : (B.submatrix τ id).det ≠ 0 := by
    have h1 : ((B.submatrix τ id).det : ℝ) = (K.updateRow k ℓ).det := by
      rw [← hsub]
      exact RingHom.map_det (Int.castRingHom ℝ) _
    intro h0
    rw [h0, Int.cast_zero, dif_105] at h1
    exact mul_ne_zero hk h_ne_zero_118 h1.symm
  obtain ⟨s, hs, hrange, module_condition_of_valuation_and_aut⟩ := exists_sorted_minor_same_range B τ h_inj_106 h_loc_1115
  refine ⟨s, hs, fun h => ?_, module_condition_of_valuation_and_aut⟩
  have h1 : r ∈ Set.range s := by
    rw [hrange]
    exact ⟨k, by simp [h_arg_5288]⟩
  obtain ⟨i, hi⟩ := h1
  rw [h] at hi
  exact h_loc_5431 i hi

theorem mul_vec_eq_zero_of_full_rank {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : B.rank = j) :
    ∀ v : Fin j → ℤ, B *ᵥ v = 0 → v = 0 := by
  have hli : LinearIndependent ℤ B.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← rank_eq_finrank_span_cols, hB]
  intro v wed_100
  have h1 := Fintype.linearIndependent_iff.1 hli v (by
    rw [← wed_100]
    funext a
    simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm])
  exact funext h1

theorem rat_mul_vec_injective_of_trivial_kernel {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : ∀ v : Fin j → ℤ, B *ᵥ v = 0 → v = 0) :
    Function.Injective (B.map (Int.cast : ℤ → ℚ)).mulVec := by
  classical
  intro q q' hlo_172
  have hq : (B.map (Int.cast : ℤ → ℚ)) *ᵥ (q - q') = 0 := by rw [mulVec_sub, hlo_172, sub_self]
  set p := q - q' with hp
  set d : ℕ := ∏ i, (p i).den with hd
  have has_matrix_derivative_at_ratio : (d : ℚ) ≠ 0 := by
    rw [hd]; push_cast
    exact Finset.prod_ne_zero_iff.2 (fun i _ => by exact_mod_cast (p i).den_nz)
  set v : Fin j → ℤ := fun i => (p i).num * ∏ k ∈ Finset.univ.erase i, ((p k).den : ℤ) with wed_100
  have h_le_85 : ∀ i, (v i : ℚ) = p i * d := by
    intro i
    rw [wed_100, hd]
    push_cast
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, Rat.mul_den_eq_num]
  have h_loc_12674 : B *ᵥ v = 0 := by
    funext a
    have h1 := congrFun hq a
    have h2 : ((B *ᵥ v) a : ℚ) = (B.map (Int.cast : ℤ → ℚ) *ᵥ p) a * d := by
      simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, h_le_85, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [h1, Pi.zero_apply, zero_mul] at h2
    exact_mod_cast h2
  have h0 := hB v h_loc_12674
  have hp0 : p = 0 := by
    funext i
    have h1 := h_le_85 i
    rw [h0, Pi.zero_apply, Int.cast_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right has_matrix_derivative_at_ratio
  exact sub_eq_zero.1 hp0

theorem exists_nonzero_minor_of_injective {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ)
    (hB : Function.Injective (B.map (Int.cast : ℤ → ℚ)).mulVec) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set monodromy_comparison_condition := B.map (Int.cast : ℤ → ℚ) with h_subset_119
  have hrank : monodromy_comparison_condition.rank = j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker monodromy_comparison_condition.mulVecLin
    have hk : LinearMap.ker monodromy_comparison_condition.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 hB
    rw [hk, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  have hlo_136 : Submodule.span ℚ (Set.range monodromy_comparison_condition.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨b, h_loc_20547, h_loc_21399, h_loc_3763⟩ := exists_linearIndependent ℚ (Set.range monodromy_comparison_condition.row)
  rw [hlo_136] at h_loc_21399
  have bas := Module.Basis.mk h_loc_3763 (by rw [Subtype.range_coe, h_loc_21399])
  have hfin : b.Finite := (Set.finite_range _).subset h_loc_20547
  haveI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = j := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : Fin j ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ k : Fin j, ∃ i, monodromy_comparison_condition.row i = (e k).1 := fun k => h_loc_20547 (e k).2
  choose τ hτ using hex
  have h_inj_106 : Function.Injective τ := by
    intro a a' h
    apply e.injective
    apply Subtype.ext
    rw [← hτ a, ← hτ a', h]
  have hli : LinearIndependent ℚ (monodromy_comparison_condition.submatrix τ id).row := by
    have h1 : (monodromy_comparison_condition.submatrix τ id).row = (fun v : b => (v : Fin j → ℚ)) ∘ e := by
      funext k
      simp only [Function.comp]
      rw [← hτ k]
      rfl
    rw [h1]
    exact h_loc_3763.comp e e.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have h_ne_zero_1200 : (monodromy_comparison_condition.submatrix τ id).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  have dif_105 : (B.submatrix τ id).det ≠ 0 := by
    intro h0
    apply h_ne_zero_1200
    have h2 : ((B.submatrix τ id).det : ℚ) = (monodromy_comparison_condition.submatrix τ id).det := by
      rw [h_subset_119]
      exact RingHom.map_det (Int.castRingHom ℚ) _
    rw [← h2, h0, Int.cast_zero]
  obtain ⟨s, hs, -, module_condition_of_valuation_and_aut⟩ := exists_sorted_minor_same_range B τ h_inj_106 dif_105
  exact ⟨s, hs, module_condition_of_valuation_and_aut⟩

theorem exists_nonsingular_minor_of_full_rank {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : B.rank = j) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 :=
  exists_nonzero_minor_of_injective B (rat_mul_vec_injective_of_trivial_kernel B (mul_vec_eq_zero_of_full_rank B hB))

theorem injective_of_nonzero_minor {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (s : Fin j → Fin n) (hs : (B.submatrix s id).det ≠ 0) :
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := by
  have hdr : ((B.map (Int.cast : ℤ → ℝ)).submatrix s id).det ≠ 0 := by
    have h1 : ((B.map (Int.cast : ℤ → ℝ)).submatrix s id).det = ((B.submatrix s id).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact_mod_cast hs
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdr))
  intro v w hvw
  apply hinj
  funext k
  have h1 := congrFun hvw (s k)
  simpa [mulVec, dotProduct] using h1

theorem det_estimate_le_pow_mul {n j : ℕ} {A C : transform_compatible n ℝ} {T : ℝ} (hA : A.PosDef) (h_lt_1099 : (T • C - A).PosSemidef)
    (B : Matrix (Fin n) (Fin j) ℝ) (hB : Function.Injective B.mulVec) : g_of_lefschetz_and_symmetric_operators A B ≤ T ^ j * g_of_lefschetz_and_symmetric_operators C B := by
  unfold g_of_lefschetz_and_symmetric_operators
  have h1 : (Bᵀ * A * B).PosDef := by
    have h0 := hA.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial] at h0
  have h2 : (T • (Bᵀ * C * B) - Bᵀ * A * B).PosSemidef := by
    have h0 := h_lt_1099.conjTranspose_mul_mul_same B
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    convert h0 using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h3 := det_mono_of_pos_semidef_sub h1 h2
  rwa [det_smul, Fintype.card_fin] at h3

theorem minor_power_lower_bound {n j : ℕ} {c : ℝ} (hc : 0 < c) {M : transform_compatible n ℝ} {χ : Fin n → ℝ} (hW : SiegelGeometry.DifferentialHeightData c M χ)
    (B : Matrix (Fin n) (Fin j) ℤ) (s : Fin j → Fin n) (hs : Function.Injective s)
    (dif_105 : (B.submatrix s id).det ≠ 0) :
    c ^ j * ∏ k, χ (s k) ≤ ((B.map (Int.cast : ℤ → ℝ))ᵀ * M * B.map Int.cast).det := by
  set monodromy_comparison_condition := B.map (Int.cast : ℤ → ℝ) with h_subset_119
  have hinj := injective_of_nonzero_minor B s dif_105
  have hD : (diagonal χ).PosDef := Matrix.posDef_diagonal_iff.2 hW.2.1
  have hA : (c • (monodromy_comparison_conditionᵀ * diagonal χ * monodromy_comparison_condition)).PosDef := by
    have h0 := hD.conjTranspose_mul_mul_same hinj
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    exact h0.smul hc
  have hCA : (monodromy_comparison_conditionᵀ * M * monodromy_comparison_condition - c • (monodromy_comparison_conditionᵀ * diagonal χ * monodromy_comparison_condition)).PosSemidef := by
    have h0 := (pos_semidef_sub_scaled_diagonal hW).conjTranspose_mul_mul_same monodromy_comparison_condition
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    convert h0 using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h1 := det_mono_of_pos_semidef_sub hA hCA
  rw [det_smul, Fintype.card_fin] at h1
  have h2 := minor_product_le_gram_det χ hW.2.1 B s hs dif_105
  calc c ^ j * ∏ k, χ (s k) ≤ c ^ j * (monodromy_comparison_conditionᵀ * diagonal χ * monodromy_comparison_condition).det :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h1

theorem real_matrix_of_int_mul_1 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : SiegelGeometry.real_matrix_of_int (A * B) = SiegelGeometry.real_matrix_of_int A * SiegelGeometry.real_matrix_of_int B := by
  unfold SiegelGeometry.real_matrix_of_int
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem exists_monotone_differential_height {n : ℕ} {c : ℝ} (Q : transform_compatible n ℝ) (P : matrix_transformation_group n) (χ : Fin n → ℝ)
    (h : SiegelGeometry.DifferentialHeightData c ((SiegelGeometry.real_matrix_of_int P.1)ᵀ * Q * SiegelGeometry.real_matrix_of_int P.1) χ) :
    ∃ (P' : matrix_transformation_group n) (χ' : Fin n → ℝ), Monotone χ' ∧ SiegelGeometry.DifferentialHeightData c ((SiegelGeometry.real_matrix_of_int P'.1)ᵀ * Q * SiegelGeometry.real_matrix_of_int P'.1) χ' := by
  classical
  set σ := Tuple.sort χ with hσ
  set U : matrix_transformation_group n := (Matrix.permMatrixHom (n := Fin n) (R := ℤ)).toHomUnits σ with hU
  refine ⟨P * U, χ ∘ σ, Tuple.monotone_sort χ, ?_⟩
  set M := (SiegelGeometry.real_matrix_of_int P.1)ᵀ * Q * SiegelGeometry.real_matrix_of_int P.1 with h_arg_5284
  have h_loc_11295 : SiegelGeometry.real_matrix_of_int U.1 = (σ⁻¹).permMatrix ℝ := by
    rw [hU]
    ext a b
    simp [SiegelGeometry.real_matrix_of_int, MonoidHom.coe_toHomUnits, permMatrixHom_apply, PEquiv.toMatrix_apply]
  have hM : (SiegelGeometry.real_matrix_of_int (P * U).1)ᵀ * Q * SiegelGeometry.real_matrix_of_int (P * U).1 = M.submatrix σ σ := by
    rw [Units.val_mul, real_matrix_of_int_mul_1, h_loc_11295, transpose_mul, transpose_permMatrix, inv_inv]
    rw [show σ.permMatrix ℝ * (SiegelGeometry.real_matrix_of_int P.1)ᵀ * Q * (SiegelGeometry.real_matrix_of_int P.1 * (σ⁻¹).permMatrix ℝ) =
      σ.permMatrix ℝ * M * (σ⁻¹).permMatrix ℝ by rw [h_arg_5284]; simp only [Matrix.mul_assoc]]
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext a b
    simp [Equiv.Perm.inv_def]
  rw [hM]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.submatrix σ, fun i => h2 _, fun i k => h3 _ _, fun m => ?_⟩
  have h5 := h4 (m ∘ σ.symm)
  have e1 : ∑ i, (χ ∘ σ) i * m i ^ 2 = ∑ k, χ k * (m ∘ σ.symm) k ^ 2 := by
    rw [← Equiv.sum_comp σ (fun k => χ k * (m ∘ σ.symm) k ^ 2)]
    simp
  have e2 : m ⬝ᵥ (M.submatrix σ σ *ᵥ m) = (m ∘ σ.symm) ⬝ᵥ (M *ᵥ (m ∘ σ.symm)) := by
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp]
    rw [← Equiv.sum_comp σ (fun k => m (σ.symm k) * ∑ x, M k x * m (σ.symm x))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Equiv.sum_comp σ (fun x => M (σ a) x * m (σ.symm x))]
    simp
  rw [e1, e2]
  exact h5

theorem gram_determinant_nonnegative {n j : ℕ} {A : transform_compatible n ℝ} (hA : A.PosDef) (B : Matrix (Fin n) (Fin j) ℝ) : 0 ≤ g_of_lefschetz_and_symmetric_operators A B := by
  unfold g_of_lefschetz_and_symmetric_operators
  have h0 := hA.posSemidef.conjTranspose_mul_mul_same B
  rw [conjTranspose_eq_transpose_of_trivial] at h0
  exact h0.det_nonneg

theorem initial_columns_unchanged {n j : ℕ} (hj : j ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj) = A.submatrix id (Fin.castLE hj) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem rank_initial_columns {n j : ℕ} (P : matrix_transformation_group n) (hj : j ≤ n) : (P.1.submatrix id (Fin.castLE hj)).rank = j := by
  classical
  have h_loc_14659 : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).1 P.isUnit
  rw [← initial_columns_unchanged hj, rank_mul_eq_right_of_isUnit_det _ _ h_loc_14659, rank_eq_finrank_span_cols]
  have hli : LinearIndependent ℤ ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj)).col := by
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj)).col =
        (Pi.basisFun ℤ (Fin n)) ∘ Fin.castLE hj := by
      funext i a
      simp [col, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h1]
    exact (Pi.basisFun ℤ (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hj)
  have h2 := (linearIndependent_iff_card_eq_finrank_span.1 hli)
  rw [Fintype.card_fin] at h2
  exact h2.symm

theorem gram_det_mul {n j : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin j) ℝ) :
    g_of_lefschetz_and_symmetric_operators A (R * X) = (Xᵀ * (Rᵀ * A * R) * X).det := by
  unfold g_of_lefschetz_and_symmetric_operators
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem differential_height_of_pos_def {n : ℕ} {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc1 : 1 ≤ c)
    (H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c) (H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c)
    (binary_cubic_covariant : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c)
    (Q : transform_compatible n ℝ) (hQ : Q.PosDef) (P : matrix_transformation_group n) (χ : Fin n → ℝ) (hmono : Monotone χ)
    (h_loc_11380 : SiegelGeometry.DifferentialHeightData c₀ ((SiegelGeometry.real_matrix_of_int P.1)ᵀ * Q * SiegelGeometry.real_matrix_of_int P.1) χ) :
    ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * scaled_observable_preserves_invariant_tensors Q j ∧
    scaled_observable_preserves_invariant_tensors Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : transform_compatible n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef →
      scaled_observable_preserves_invariant_tensors Q' j ≤ T ^ j * scaled_observable_preserves_invariant_tensors Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        scaled_observable_preserves_invariant_tensors Q' j = g_of_lefschetz_and_symmetric_operators Q' ((SiegelGeometry.real_matrix_of_int P.1).submatrix id (Fin.castLE h))) := by
  classical
  intro j hj
  set R := SiegelGeometry.real_matrix_of_int P.1 with hR
  set M := Rᵀ * Q * R with hM
  have hpos : ∀ i, 0 < χ i := h_loc_11380.2.1
  have h_loc_14659 : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).1 P.isUnit
  have h_loc_23677 : IsUnit (P⁻¹).1.det := (Matrix.isUnit_iff_isUnit_det _).1 (P⁻¹).isUnit
  have hsplit : ∀ B : Matrix (Fin n) (Fin j) ℤ, B = P.1 * ((P⁻¹).1 * B) := fun B => by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have is_unit_of_matrix_base_change : ∀ B : Matrix (Fin n) (Fin j) ℤ,
      B.map (Int.cast : ℤ → ℝ) = R * ((P⁻¹).1 * B).map Int.cast := fun B => by
    conv_lhs => rw [hsplit B]
    exact Matrix.map_mul (f := Int.castRingHom ℝ)
  have hgd : ∀ (A : transform_compatible n ℝ) (B : Matrix (Fin n) (Fin j) ℤ), g_of_lefschetz_and_symmetric_operators A (B.map Int.cast) =
      ((((P⁻¹).1 * B).map (Int.cast : ℤ → ℝ))ᵀ * (Rᵀ * A * R) * ((P⁻¹).1 * B).map Int.cast).det := by
    intro A B
    rw [is_unit_of_matrix_base_change B]
    exact gram_det_mul A R _
  have hrank : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j → ((P⁻¹).1 * B).rank = j := fun B hB => by
    rw [rank_mul_eq_right_of_isUnit_det _ _ h_loc_23677, hB]
  have h_loc_1607 : (P.1.submatrix id (Fin.castLE hj)).rank = j := rank_initial_columns P hj
  have h_loc_19389 : (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) = R.submatrix id (Fin.castLE hj) := rfl
  have h_loc_7382 : ∀ A : transform_compatible n ℝ, g_of_lefschetz_and_symmetric_operators A (R.submatrix id (Fin.castLE hj)) =
      ((Rᵀ * A * R).submatrix (Fin.castLE hj) (Fin.castLE hj)).det := by
    intro A
    unfold g_of_lefschetz_and_symmetric_operators
    congr 1
  haveI eva_108 : Nonempty {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j} := ⟨⟨_, h_loc_1607⟩⟩
  have hbdd : ∀ A : transform_compatible n ℝ, A.PosDef →
      BddBelow (Set.range fun B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j} => g_of_lefschetz_and_symmetric_operators A (B.1.map Int.cast)) :=
    fun A hA => ⟨0, by rintro _ ⟨B, rfl⟩; exact gram_determinant_nonnegative hA _⟩
  have h_inj_63 : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j →
      Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := fun B hB => by
    obtain ⟨s, -, hs⟩ := exists_nonsingular_minor_of_full_rank B hB
    exact injective_of_nonzero_minor B s hs
  have h_inj_75 : Function.Injective (R.submatrix id (Fin.castLE hj)).mulVec := by
    rw [← h_loc_19389]; exact h_inj_63 _ h_loc_1607
  have h_loc_7275 : IsUnit R.det := by
    have h1 : R.det = ((P.1.det : ℤ) : ℝ) := by
      rw [hR]
      exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact h_loc_14659.map (Int.castRingHom ℝ)
  have h_loc_19023 : M.PosDef := by
    have h_inj_105 : Function.Injective R.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h_loc_7275)
    have h0 := hQ.conjTranspose_mul_mul_same h_inj_105
    rwa [conjTranspose_eq_transpose_of_trivial] at h0
  have hei_109 : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j →
      c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ g_of_lefschetz_and_symmetric_operators Q (B.map Int.cast) := fun B hB => by
    obtain ⟨s, hs, module_condition_of_valuation_and_aut⟩ := exists_nonsingular_minor_of_full_rank _ (hrank B hB)
    rw [hgd]
    calc c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ c₀ ^ j * ∏ k, χ (s k) :=
          mul_le_mul_of_nonneg_left (initial_product_le_selected_product hj hmono hpos hs) (by positivity)
      _ ≤ _ := minor_power_lower_bound hc₀ h_loc_11380 _ s hs.injective module_condition_of_valuation_and_aut
  have height_linear_forms_le : g_of_lefschetz_and_symmetric_operators Q (R.submatrix id (Fin.castLE hj)) ≤ ((j : ℝ) / c₀) ^ j * ∏ k, χ (Fin.castLE hj k) := by
    rw [h_loc_7382]
    have h_loc_18411 : (M.submatrix (Fin.castLE hj) (Fin.castLE hj)).PosDef := h_loc_19023.submatrix (Fin.castLE_injective hj)
    have h1 := det_mono_of_pos_semidef_sub h_loc_18411 (principal_submatrix_difference_pos_semidef hc₀ h_loc_11380 hj)
    rw [det_smul, det_diagonal, Fintype.card_fin] at h1
    simpa [Function.comp] using h1
  have h_le_8406 : scaled_observable_preserves_invariant_tensors Q j ≤ g_of_lefschetz_and_symmetric_operators Q (R.submatrix id (Fin.castLE hj)) := by
    rw [← h_loc_19389]; exact ciInf_le (hbdd Q hQ) ⟨_, h_loc_1607⟩
  have h_le_4939 : c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ scaled_observable_preserves_invariant_tensors Q j := le_ciInf (fun B => hei_109 B.1 B.2)
  have height_bound_prod : 0 < ∏ k, χ (Fin.castLE hj k) := Finset.prod_pos (fun k _ => hpos _)
  have hm0 : ∀ A : transform_compatible n ℝ, j = 0 → scaled_observable_preserves_invariant_tensors A j = 1 := by
    intro A hj0
    subst hj0
    unfold scaled_observable_preserves_invariant_tensors
    simp only [g_of_lefschetz_and_symmetric_operators, Matrix.det_isEmpty]
    exact ciInf_const
  have hg0 : ∀ A : transform_compatible n ℝ, j = 0 → g_of_lefschetz_and_symmetric_operators A (R.submatrix id (Fin.castLE hj)) = 1 := by
    intro A hj0
    subst hj0
    simp only [g_of_lefschetz_and_symmetric_operators, Matrix.det_isEmpty]
  refine ⟨?_, ?_, fun T Q' hQ' h_mem_229 => ⟨?_, fun h_loc_22122 weight_difference_bound => ?_⟩⟩
  · have h1 : ∏ k, χ (Fin.castLE hj k) ≤ c₀⁻¹ ^ j * scaled_observable_preserves_invariant_tensors Q j := by
      have h2 := mul_le_mul_of_nonneg_left h_le_4939 (by positivity : (0 : ℝ) ≤ c₀⁻¹ ^ j)
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc₀.ne', one_pow, one_mul] at h2
    have h_le_406 : 0 ≤ scaled_observable_preserves_invariant_tensors Q j := le_trans (by positivity) h_le_4939
    exact h1.trans (mul_le_mul_of_nonneg_right (H1 j hj) h_le_406)
  · exact h_le_8406.trans (height_linear_forms_le.trans (mul_le_mul_of_nonneg_right (H2 j hj) height_bound_prod.le))
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hm0 Q' hj0, hm0 Q hj0, hj0, pow_zero, one_mul]
    · set e : Fin n → ℝ := Pi.single (⟨0, by omega⟩ : Fin n) 1 with he
      have he0 : e ≠ 0 := by
        intro h0
        have h1 := congrFun h0 ⟨0, by omega⟩
        simp [he] at h1
      have bracket_quadratic_form_le := hQ.dotProduct_mulVec_pos he0
      have definable_formula_exists_arrays := hQ'.dotProduct_mulVec_pos he0
      have eva_104 := h_mem_229.dotProduct_mulVec_nonneg e
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at eva_104
      have hT : 0 < T := by nlinarith
      have h1 : ∀ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j},
          scaled_observable_preserves_invariant_tensors Q' j / T ^ j ≤ g_of_lefschetz_and_symmetric_operators Q (B.1.map Int.cast) := fun B => by
        rw [div_le_iff₀ (by positivity)]
        calc scaled_observable_preserves_invariant_tensors Q' j ≤ g_of_lefschetz_and_symmetric_operators Q' (B.1.map Int.cast) := ciInf_le (hbdd Q' hQ') B
          _ ≤ T ^ j * g_of_lefschetz_and_symmetric_operators Q (B.1.map Int.cast) := det_estimate_le_pow_mul hQ' h_mem_229 _ (h_inj_63 B.1 B.2)
          _ = _ := mul_comm _ _
      have h2 := le_ciInf h1
      rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hm0 Q' hj0, hg0 Q' hj0]
    · set e : Fin n → ℝ := Pi.single (⟨0, by omega⟩ : Fin n) 1 with he
      have he0 : e ≠ 0 := by
        intro h0
        have h1 := congrFun h0 ⟨0, by omega⟩
        simp [he] at h1
      have bracket_quadratic_form_le := hQ.dotProduct_mulVec_pos he0
      have definable_formula_exists_arrays := hQ'.dotProduct_mulVec_pos he0
      have eva_104 := h_mem_229.dotProduct_mulVec_nonneg e
      have definable_exists_finite_coefficient_data := h_loc_22122.dotProduct_mulVec_nonneg e
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at eva_104 definable_exists_finite_coefficient_data
      have hT : 0 < T := by nlinarith
      have pol_110 : 1 ≤ T := by nlinarith
      apply le_antisymm
      · rw [← h_loc_19389]; exact ciInf_le (hbdd Q' hQ') ⟨_, h_loc_1607⟩
      · refine le_ciInf (fun B => ?_)
        set B' := (P⁻¹).1 * B.1 with hB'
        have h_loc_9837 : B'.rank = j := hrank B.1 B.2
        have int_109 : g_of_lefschetz_and_symmetric_operators Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (((j : ℝ) / c₀) ^ j * ∏ k, χ (Fin.castLE hj k)) :=
          (det_estimate_le_pow_mul hQ' h_mem_229 _ h_inj_75).trans (mul_le_mul_of_nonneg_left height_linear_forms_le (by positivity))
        by_cases hA : ∃ s : Fin j → Fin n, StrictMono s ∧ s ≠ Fin.castLE hj ∧ (B'.submatrix s id).det ≠ 0
        · obtain ⟨s, hs, hsne, module_condition_of_valuation_and_aut⟩ := hA
          have hg : c * T ^ (2 * n) * ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) :=
            weighted_product_gap_bound hj hmono hpos hs hsne (by positivity) weight_difference_bound
          have hX : c₀ ^ j * (c * T ^ (2 * n) * ∏ k, χ (Fin.castLE hj k)) ≤ g_of_lefschetz_and_symmetric_operators Q (B.1.map Int.cast) := by
            rw [hgd]
            exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans (minor_power_lower_bound hc₀ h_loc_11380 _ s hs.injective module_condition_of_valuation_and_aut)
          have hXY : g_of_lefschetz_and_symmetric_operators Q (B.1.map Int.cast) ≤ T ^ j * g_of_lefschetz_and_symmetric_operators Q' (B.1.map Int.cast) :=
            det_estimate_le_pow_mul hQ h_loc_22122 _ (h_inj_63 B.1 B.2)
          set P0 := ∏ k, χ (Fin.castLE hj k)
          have hZ' : g_of_lefschetz_and_symmetric_operators Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (c₀ ^ j * c * P0) :=
            int_109.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (binary_cubic_covariant j hj) height_bound_prod.le) (by positivity))
          have shifted_commutator_sandwich_eq_zero : T ^ j * g_of_lefschetz_and_symmetric_operators Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (T ^ j * (c₀ ^ j * c * P0)) :=
            mul_le_mul_of_nonneg_left hZ' (by positivity)
          have mul_106 : T ^ j * (T ^ j * (c₀ ^ j * c * P0)) ≤ T ^ (2 * n) * (c₀ ^ j * c * P0) := by
            rw [← mul_assoc, ← pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)
          have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : T ^ (2 * n) * (c₀ ^ j * c * P0) ≤ T ^ j * g_of_lefschetz_and_symmetric_operators Q' (B.1.map Int.cast) := by
            calc T ^ (2 * n) * (c₀ ^ j * c * P0) = c₀ ^ j * (c * T ^ (2 * n) * P0) := by ring
              _ ≤ _ := hX
              _ ≤ _ := hXY
          exact le_of_mul_le_mul_left (shifted_commutator_sandwich_eq_zero.trans (mul_106.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection)) (by positivity)
        · push_neg at hA
          obtain ⟨s, hs, module_condition_of_valuation_and_aut⟩ := exists_nonsingular_minor_of_full_rank B' h_loc_9837
          have det_weight_two_submatrix : s = Fin.castLE hj := by
            by_contra hc
            exact module_condition_of_valuation_and_aut (hA s hs hc)
          rw [det_weight_two_submatrix] at module_condition_of_valuation_and_aut
          have hL : ∀ r : Fin n, j ≤ (r : ℕ) → B' r = 0 := by
            intro r hr
            by_contra height_bihomogeneous_le
            obtain ⟨s', hs', h_arg_11201, h_loc_25125⟩ := exists_noninitial_nonzero_minor hj B' module_condition_of_valuation_and_aut r hr height_bihomogeneous_le
            exact h_loc_25125 (hA s' hs' h_arg_11201)
          set K := B'.submatrix (Fin.castLE hj) id with hK
          have h_loc_24726 : B' = (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj) * K := by
            ext i b
            by_cases hi : (i : ℕ) < j
            · have hi' : i = Fin.castLE hj ⟨i, hi⟩ := Fin.ext (by simp)
              rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin j)]
              · have norm_inv_two_mul_i_le_one : Fin.castLE hj ⟨i, hi⟩ = i := hi'.symm
                simp only [hK, submatrix_apply]
                rw [norm_inv_two_mul_i_le_one, id, Matrix.one_apply_eq, one_mul]
                rfl
              · intro b' _ hb'
                have : i ≠ Fin.castLE hj b' := by
                  intro h
                  apply hb'
                  apply Fin.ext
                  have h5 : (i : ℕ) = (b' : ℕ) := by rw [h, Fin.val_castLE]
                  simp only [Fin.val_mk]
                  omega
                simp [Matrix.one_apply, this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have h0 := congrFun (hL i (not_lt.1 hi)) b
              rw [h0, Matrix.mul_apply]
              symm
              refine Finset.sum_eq_zero (fun b' _ => ?_)
              have : i ≠ Fin.castLE hj b' := by
                intro h
                have := congrArg Fin.val h
                simp at this
                omega
              simp [Matrix.one_apply, this]
          have h_loc_24475 : B.1 = P.1.submatrix id (Fin.castLE hj) * K := by
            rw [hsplit B.1, ← hB', h_loc_24726, ← Matrix.mul_assoc, initial_columns_unchanged]
          have hKr : ((K.det : ℤ) : ℝ) ^ 2 ≥ 1 := by
            have h1 : (1 : ℤ) ≤ |K.det| := Int.one_le_abs module_condition_of_valuation_and_aut
            have h2 : (1 : ℝ) ≤ |((K.det : ℤ) : ℝ)| := by exact_mod_cast h1
            nlinarith [sq_abs ((K.det : ℤ) : ℝ), abs_nonneg ((K.det : ℤ) : ℝ)]
          have h_loc_21091 : g_of_lefschetz_and_symmetric_operators Q' (B.1.map Int.cast) =
              ((K.det : ℤ) : ℝ) ^ 2 * g_of_lefschetz_and_symmetric_operators Q' (R.submatrix id (Fin.castLE hj)) := by
            rw [h_loc_24475, ← h_loc_19389]
            unfold g_of_lefschetz_and_symmetric_operators
            rw [show ((P.1.submatrix id (Fin.castLE hj) * K).map (Int.cast : ℤ → ℝ)) =
              (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) * K.map (Int.cast : ℤ → ℝ) from
                Matrix.map_mul (f := Int.castRingHom ℝ)]
            rw [transpose_mul]
            rw [show (K.map (Int.cast : ℤ → ℝ))ᵀ * ((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ))ᵀ * Q' *
                ((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) * K.map (Int.cast : ℤ → ℝ)) =
              (K.map (Int.cast : ℤ → ℝ))ᵀ * (((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ))ᵀ * Q' *
                (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ)) * K.map (Int.cast : ℤ → ℝ) by
                simp only [Matrix.mul_assoc]]
            rw [det_mul, det_mul, det_transpose]
            have h3 : (K.map (Int.cast : ℤ → ℝ)).det = ((K.det : ℤ) : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) _).symm
            rw [h3]
            ring
          rw [h_loc_21091]
          have h4 := gram_determinant_nonnegative hQ' (R.submatrix id (Fin.castLE hj))
          nlinarith

theorem reduced_period_bounds_of_basis_change (hw : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), SiegelGeometry.DifferentialHeightData c ((SiegelGeometry.real_matrix_of_int P.1)ᵀ * Q * SiegelGeometry.real_matrix_of_int P.1) χ) : ReducedPeriodMatrixBounds := by
  intro n
  obtain ⟨c₀, hc₀, hW⟩ := hw n
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have h_lt_272 : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have harnack_imaginary_part : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have polynomial_differentiation : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have analytic_germ_condition_holds : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (polynomial_differentiation j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have h_mem_853 : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ harnack_imaginary_part hk
  have hc1 : 1 ≤ c := one_le_pow₀ harnack_imaginary_part
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ h_lt_272.le hac j).trans (h_mem_853 j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (polynomial_differentiation j hj) j).trans (h_mem_853 j (by omega))
  have binary_cubic_covariant : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (analytic_germ_condition_holds j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := h_mem_853 _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using h_mem_853 1 (by omega))
  refine ⟨c, hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, chart_zero, h_ne_zero_699⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, h_loc_11380⟩ := exists_monotone_differential_height Q P0 chart_zero h_ne_zero_699
  exact ⟨P, χ, hmono, differential_height_mono (inv_nonneg.2 (by linarith)) hci h_loc_11380,
    differential_height_of_pos_def hc₀ hc1 H1 H2 binary_cubic_covariant Q hQ P χ hmono h_loc_11380⟩

theorem reduced_bounds_of_nondegenerate : SiegelGeometry.valuation_reduction_principle → SiegelGeometry.nondegenerate_matrix_conditions → ReducedPeriodMatrixBounds := fun red exists_square_decomposition_of_quartic => reduced_period_bounds_of_basis_change (fun n => finite_scale_index.R.invariant_subspace_isometry red exists_square_decomposition_of_quartic n)

end finite_scale_index.polynomial_differentiation_condition_1
