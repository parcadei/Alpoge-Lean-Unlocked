module
public import P.AffineRatioCover_M31523

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open Fintype (card)

private lemma projective_point_field_condition_mono_1 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (hP : projective_point_field_condition X b P) : projective_point_field_condition X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma genus_bound_mono_1 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a k' :=
  Nat.pow_le_pow_right (by omega) h

private lemma genus_bound_three_add_two_le (a : ℕ) : submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 5 := by
  unfold submodule_dimension_bound_of_span
  have h2 : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h2 ⊢
  have h1 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : c ^ 3 + c ^ 3 ≤ c ^ 4 := by
    have e : c ^ 4 = c * c ^ 3 := by ring
    rw [e]; nlinarith
  have h4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma arithmetic_scale_of_bound_le {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.ArithmeticScaleConditions a X L k) (ha : a ≤ L') (hle : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) : 𝒢.ArithmeticScaleConditions a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hS => h.2.2.2 H hH
    (projective_point_field_condition_mono_1 (by have := h.2.2.1; omega) (polynomial_size_bounds_mono_2 hle) hS)⟩

private lemma place_val_zero {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 0 = 0 := by
  rw [w_arith.V.FieldValuedPoint.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.zero_mem)]
  exact map_zero 𝒢.z.φ

private lemma val_100 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 1 = 1 := by
  rw [w_arith.V.FieldValuedPoint.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.one_mem)]
  exact map_one 𝒢.z.φ

private lemma dot_product_zero_of_mem_span {R ι ν : Type} [CommRing R] [Fintype ν]
    {u : ι → ν → R} {x : ν → R} (hx : ∀ i, u i ⬝ᵥ x = 0) {w : ν → R}
    (hw : w ∈ Submodule.span R (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx i
  | zero => simp
  | add w w' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c w _ h1 => rw [smul_dotProduct, h1, smul_zero]

private def sum_by_column {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] (col : τ → ν)
    (x : τ → R) : ν → R :=
  fun l => ∑ t, if col t = l then x t else 0

private lemma dot_product_column_sum {R τ ν : Type} [CommSemiring R] [Fintype τ] [Fintype ν]
    [DecidableEq ν] (col : τ → ν) (x : τ → R) (w : ν → R) :
    w ⬝ᵥ sum_by_column col x = ∑ t, w (col t) * x t := by
  simp only [dotProduct, sum_by_column, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite]

private lemma extend_column_apply_image {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (x : τ → R) (t : τ) : sum_by_column col x (col t) = x t := by
  unfold sum_by_column
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [show col t' ≠ col t from fun e => h (hcol e)])
    (by simp)]
  simp

private lemma column_sum_zero_of_not_mem_range {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν]
    (col : τ → ν) (x : τ → R) {l : ν} (hl : l ∉ Set.range col) : sum_by_column col x l = 0 :=
  Finset.sum_eq_zero fun t _ => by
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨t, h⟩ hl

private lemma extend_restrict_eq_1 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (z : ν → R) (hz : ∀ l ∉ Set.range col, z l = 0) :
    sum_by_column col (z ∘ col) = z := by
  funext l
  by_cases hl : l ∈ Set.range col
  · obtain ⟨t, rfl⟩ := hl
    exact extend_column_apply_image hcol _ t
  · rw [column_sum_zero_of_not_mem_range col _ hl, hz l hl]

private lemma exists_siegel_combination_matrix {k ν : Type} [Field k] [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν k)
    (hB : LinearIndependent k B.row) :
    ∃ I : Fin m → ν, Function.Injective I ∧ (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hrank : B.rank = m := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : Submodule.span k (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, f, hf, hlo_136, hli⟩ := exists_linearIndependent' (K := k) B.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : card κ = m := by
    rw [← finrank_span_eq_card hli, hlo_136, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have h_linIndep_29 : LinearIndependent k (B.submatrix id (f ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp h_linIndep_29)).ne_zero

private lemma relation_coordinate_of_det_ne_zero {k ν : Type} [Field k] {m : ℕ} (B : Matrix (Fin m) ν k)
    (I : Fin m → ν) (l₀ : ν) (pre_100 : Fin m → k)
    (hc : B.submatrix id I *ᵥ pre_100 = -fun r => B r l₀) (dif_105 : (B.submatrix id I).det ≠ 0)
    (i : Fin m) :
    pre_100 i = -(B.submatrix id (Function.update I i l₀)).det / (B.submatrix id I).det := by
  have h1 : cramer (B.submatrix id I) (B.submatrix id I *ᵥ pre_100) = (B.submatrix id I).det • pre_100 := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : (B.submatrix id I).updateCol i (fun r => B r l₀) =
      B.submatrix id (Function.update I i l₀) := by
    ext r t
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  have h3 := congr_fun h1 i
  rw [hc, map_neg, Pi.neg_apply, cramer_apply, h2, Pi.smul_apply, smul_eq_mul] at h3
  field_simp
  linear_combination -h3

private lemma log_height_minor_ratio_le {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (J J' : Fin m → ν) :
    logHeight₁ (-(B.submatrix id J').det / (B.submatrix id J).det) ≤ system_height_weight B := by
  rw [neg_div, logHeight₁_neg, logHeight₁_div_eq_logHeight]
  have e : ![(B.submatrix id J').det, (B.submatrix id J).det] =
      (fun I : Fin m → ν => (B.submatrix id I).det) ∘ ![J', J] := by
    ext t; fin_cases t <;> rfl
  rw [e]
  exact logHeight_comp_le _ _

theorem prime_independence_polynomial_family : prime_independence_criterion_1 := by
  intro h_loc_1609 h_loc_3778 hIB 𝒢 a X L j h κ ν _ _ v Ψ hR hν hj0 h_ne_28 hF hΨ hH heq eva_108
  classical
  have hX : 2 ≤ X := hR.2.2.1
  have h_ne_zero_72 : a ≤ L := hR.2.1
  have hc : L + submodule_dimension_bound_of_span a 3 + submodule_dimension_bound_of_span a 2 ≤ L + submodule_dimension_bound_of_span a 5 := by have := genus_bound_three_add_two_le a; omega
  have h_le_7490 : 𝒢.ArithmeticScaleConditions a X L 4 :=
    arithmetic_scale_of_bound_le hR h_ne_zero_72 (by have := genus_bound_mono_1 a (show 4 ≤ 5 by norm_num); omega)
  have hR₁ : 𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 3) 2 := arithmetic_scale_of_bound_le hR (by omega) hc
  obtain ⟨h_loc_24784, m, ℓ, hlen, h_mem_799, hind, h_loc_8334⟩ := hIB 𝒢 a X L j κ ν v Ψ h_le_7490 hν h_ne_28.le hF hΨ
  obtain ⟨h_arg_10333, h_loc_212, -⟩ := h_loc_3778 ℚ 𝒢 a X (L + submodule_dimension_bound_of_span a 3) hR₁
  have hmono : ∀ {L' L''} f, L' ≤ L'' → 𝒢.EquivariantDomainMap X L' f → 𝒢.EquivariantDomainMap X L'' f :=
    fun {L' L''} f h1 h2 => (h_loc_1609 ℚ 𝒢 a X L').1 X L'' f (by omega) le_rfl h1 h2
  have exists_mvpolynomial_of_bivariate := (h_loc_1609 ℚ 𝒢 a X L).2.2.2.1 (Fin 0) (Fin.elim0 : Fin 0 → 𝒢.K)
  have house_zero_2 : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) 0 := by
    simpa using exists_mvpolynomial_of_bivariate 0 hR.1 h_ne_zero_72 hX (by simp) (fun l => l.elim0) ⟨by simp, by simp [coefficient_height]⟩
  have bounded_field_representation_one : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) 1 := by
    simpa using exists_mvpolynomial_of_bivariate 1 hR.1 h_ne_zero_72 hX (by simp) (fun l => l.elim0)
      ⟨by simp, by simpa [coefficient_height] using Nat.one_le_pow _ _ (show 0 < X by omega)⟩
  have h13 : L + submodule_dimension_bound_of_span a 1 ≤ L + submodule_dimension_bound_of_span a 3 := by have := genus_bound_mono_1 a (show 1 ≤ 3 by norm_num); omega
  have h_lt_190 : L + submodule_dimension_bound_of_span a 1 ≤ L + submodule_dimension_bound_of_span a 5 := by have := genus_bound_mono_1 a (show 1 ≤ 5 by norm_num); omega
  let R : Matrix (Fin m) ν 𝒢.K := Matrix.of fun i l => iterated_derivation v (ℓ i) (Ψ l)
  have h_loc_11311 : ∀ i l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (R i l) := fun i l => h_loc_24784 (ℓ i) (hlen i).le l
  let is_analytic_over : Matrix (Fin m) ν ℚ := R.map 𝒢.z.val
  have h_loc_8535 : Submodule.span ℚ (Set.range is_analytic_over.row) = 𝒢.rational_relation_space v Ψ j := h_loc_8334
  have h_linIndep_57 : LinearIndependent ℚ is_analytic_over.row := hind
  have h_loc_19067 : Module.finrank ℚ (𝒢.rational_relation_space v Ψ j) = m := by
    rw [← h_loc_8535, finrank_span_eq_card h_linIndep_57, Fintype.card_fin]
  have h_loc_13793 : Submodule.span 𝒢.K (Set.range R.row) = factorial_bound_absorption v Ψ j := h_mem_799
  obtain ⟨m', B, h_arg_3249, h_arg_2178, h_ne_zero_85⟩ := hH
  obtain rfl : m = m' := by rw [← h_loc_19067, ← h_arg_2178, finrank_span_eq_card h_arg_3249, Fintype.card_fin]
  obtain ⟨I, h_inj_113, h_arg_14391⟩ := exists_siegel_combination_matrix B h_arg_3249
  have h_lt_1267 : m < card ν := by
    have := Submodule.finrank_lt eva_108
    rwa [h_loc_19067, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Set.range I := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  let col : Option (Fin m) → ν := fun t => t.elim l₀ I
  have hcol : Function.Injective col := by
    rintro (_ | i) (_ | i') e
    · rfl
    · exact absurd ⟨i', e.symm⟩ hl₀
    · exact absurd ⟨i, e⟩ hl₀
    · exact congrArg some (h_inj_113 e)
  have hrange : ∀ l ∉ Set.range col, l ∉ Set.range I ∧ l ≠ l₀ := fun l hl =>
    ⟨fun ⟨i, e⟩ => hl ⟨some i, e⟩, fun e => hl ⟨none, e.symm⟩⟩
  let M : Matrix (Option (Fin m)) (Option (Fin m)) 𝒢.K :=
    Matrix.of fun r t => r.elim (if t = none then 1 else 0) fun k => R k (col t)
  have h_loc_13691 : ∀ k t, M (some k) t = R k (col t) := fun _ _ => rfl
  have h_loc_21425 : ∀ t, M none t = if t = none then 1 else 0 := fun _ => rfl
  have h_loc_386 : ∀ r t, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (M r t) := by
    rintro (_ | k) t
    · rw [h_loc_21425]
      split_ifs
      · exact hmono _ h13 bounded_field_representation_one
      · exact hmono _ h13 house_zero_2
    · exact h_loc_11311 k (col t)
  have h_le_5845 : card (Option (Fin m)) ≤ a := by simp; omega
  obtain ⟨-, h_arg_9462, h_arg_10110⟩ := h_loc_212 (Option (Fin m)) M h_le_5845 h_loc_386
  let N : Matrix (Option (Fin m)) (Option (Fin m)) ℚ := M.map 𝒢.z.val
  have h_loc_18309 : ∀ k t, N (some k) t = is_analytic_over k (col t) := fun _ _ => rfl
  have h_loc_16155 : ∀ t, N none t = if t = none then 1 else 0 := by
    intro t
    change 𝒢.z.val (M none t) = _
    rw [h_loc_21425]
    split_ifs
    · exact val_100 𝒢
    · exact place_val_zero 𝒢
  have h_loc_14619 : ∀ x : ν → ℚ, (∀ k, is_analytic_over k ⬝ᵥ x = 0) → ∀ r, B r ⬝ᵥ x = 0 := by
    intro x hx r
    refine dot_product_zero_of_mem_span (u := is_analytic_over.row) hx ?_
    rw [h_loc_8535, ← h_arg_2178]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hBI : Function.Injective (B.submatrix id I).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h_arg_14391))
  have hN : IsUnit N := by
    rw [← mulVec_injective_iff_isUnit]
    have key : ∀ x, N *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hnone : x none = 0 := by
        have := congr_fun hx none
        simpa [mulVec, dotProduct, h_loc_16155] using this
      have hsome : ∀ k, ∑ i, is_analytic_over k (I i) * x (some i) = 0 := by
        intro k
        have := congr_fun hx (some k)
        simpa [mulVec, dotProduct, h_loc_18309, Fintype.sum_option, hnone, col] using this
      have hz : ∀ r, B r ⬝ᵥ sum_by_column I (fun i => x (some i)) = 0 :=
        h_loc_14619 _ fun k => by rw [dot_product_column_sum]; exact hsome k
      have hx' : (fun i => x (some i)) = 0 := hBI (by
        rw [mulVec_zero]
        funext r
        have := hz r
        rw [dot_product_column_sum] at this
        simpa [mulVec, dotProduct] using this)
      funext t
      rcases t with _ | i
      · exact hnone
      · exact congr_fun hx' i
    intro x x' e
    exact sub_eq_zero.mp (key (x - x') (by rw [mulVec_sub, e, sub_self]))
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN)
  have h_loc_14957 : IsUnit M.det := by
    by_contra dif_105
    have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M dif_105
    have h1 : N⁻¹ = 0 := by
      rw [← h_arg_10110, h0]
      ext r t
      simp [place_val_zero]
    have h2 := congr_fun (congr_fun hNN none) none
    rw [h1, mul_zero] at h2
    simp at h2
  have h_loc_10984 : M * M⁻¹ = 1 := mul_nonsing_inv M h_loc_14957
  let y : ν → 𝒢.K := sum_by_column col fun t => M⁻¹ t none
  let c : ν → ℚ := sum_by_column col fun t => N⁻¹ t none
  have hyc : ∀ l, 𝒢.z.val (y l) = c l := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      simp only [y, c, extend_column_apply_image hcol]
      rw [← h_arg_10110]
      rfl
    · simp only [y, c, column_sum_zero_of_not_mem_range col _ hl, place_val_zero]
  have h_le_1430 : ∀ k, R k ⬝ᵥ y = 0 := by
    intro k
    rw [dot_product_column_sum]
    have := congr_fun (congr_fun h_loc_10984 (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hy₀ : y l₀ = 1 := by
    have := congr_fun (congr_fun h_loc_10984 none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [h_loc_21425, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (extend_column_apply_image hcol _ none).trans this
  have h_loc_1719 : ∀ k, is_analytic_over k ⬝ᵥ c = 0 := by
    intro k
    rw [dot_product_column_sum]
    have := congr_fun (congr_fun hNN (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hc₀ : c l₀ = 1 := by
    have := congr_fun (congr_fun hNN none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [h_loc_16155, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (extend_column_apply_image hcol _ none).trans this
  have h_loc_8696 : Ψ ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    rw [h_loc_13793]
    exact Submodule.subset_span ⟨[], hj0, rfl⟩
  have hrel : ∑ l, y l * Ψ l = 0 := by
    have := dot_product_zero_of_mem_span (u := R.row) h_le_1430 h_loc_8696
    rw [dotProduct_comm] at this
    exact this
  have hstab : ∀ (i : κ) k, (fun l => v i (R k l)) ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    intro i k
    let S : Matrix (Option (Fin m)) ν 𝒢.K :=
      Matrix.of fun r l => r.elim (v i (R k l)) fun k' => R k' l
    have h_loc_21834 : ∀ r l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (S r l) := by
      rintro (_ | k') l
      · exact h_loc_24784 (i :: ℓ k) (by simp only [List.length_cons]; have := hlen k; omega) l
      · exact h_loc_11311 k' l
    have h_loc_24510 : Submodule.span ℚ (Set.range (S.map 𝒢.z.val).row) = 𝒢.rational_relation_space v Ψ j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(_ | k'), rfl⟩
        · rw [heq]
          exact Submodule.subset_span
            ⟨i :: ℓ k, by simp only [List.length_cons]; have := hlen k; omega, rfl⟩
        · rw [← h_loc_8535]
          exact Submodule.subset_span ⟨k', rfl⟩
      · rw [← h_loc_8535]
        exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    have hrS : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range S.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← h_arg_10333 _ _ S hν h_loc_21834, rank_eq_finrank_span_row, h_loc_24510, h_loc_19067]
    have hrR : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range R.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← h_arg_10333 _ _ R hν h_loc_11311, rank_eq_finrank_span_row]
      exact (finrank_span_eq_card h_linIndep_57).trans (Fintype.card_fin m)
    have hle : Submodule.span 𝒢.K (Set.range R.row) ≤ Submodule.span 𝒢.K (Set.range S.row) :=
      Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrR.trans hrS.symm)]
    exact Submodule.subset_span ⟨none, rfl⟩
  have has_deriv_at_radial_eval : ∀ (i : κ) l, v i (y l) = 0 := by
    intro i
    let z : ν → 𝒢.K := fun l => v i (y l)
    have h_loc_8439 : ∀ l ∉ Set.range col, z l = 0 := by
      intro l hl
      simp only [z, y, column_sum_zero_of_not_mem_range col _ hl, map_zero]
    have h_loc_24989 : z l₀ = 0 := by
      simp only [z]
      rw [hy₀]
      exact (v i).map_one_eq_zero
    have h_le_1608 : ∀ k, R k ⬝ᵥ z = 0 := by
      intro k
      have h1 : (fun l => v i (R k l)) ⬝ᵥ y = 0 := dot_product_zero_of_mem_span h_le_1430 (hstab i k)
      have h2 : v i (R k ⬝ᵥ y) = 0 := by rw [h_le_1430 k, map_zero]
      have h_loc_21736 : ∑ l, y l * v i (R k l) = 0 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h2
      simp only [dotProduct, z]
      linear_combination h2 - h_loc_21736
    have h_loc_6898 : z ∘ col = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr h_loc_14957)
      rw [mulVec_zero]
      funext r
      rcases r with _ | k
      · simp only [mulVec, dotProduct, h_loc_21425, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Function.comp_apply, Pi.zero_apply]
        exact h_loc_24989
      · have := h_le_1608 k
        rw [← extend_restrict_eq_1 hcol z h_loc_8439, dot_product_column_sum] at this
        exact this
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      exact congr_fun h_loc_6898 t
    · exact h_loc_8439 l hl
  have h_loc_8062 : ∀ l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 5) (y l) := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      rw [show y (col t) = M⁻¹ t none from extend_column_apply_image hcol _ t]
      exact hmono _ hc (h_arg_9462 t none)
    · rw [show y l = 0 from column_sum_zero_of_not_mem_range col _ hl]
      exact hmono _ h_lt_190 house_zero_2
  have log_height_linear_family : 0 ≤ h := (logHeight_nonneg _).trans h_ne_zero_85
  have h_mem_2316 : B.submatrix id I *ᵥ (fun i => c (I i)) = -fun r => B r l₀ := by
    funext r
    have := h_loc_14619 c h_loc_1719 r
    rw [← extend_restrict_eq_1 hcol c (fun l hl => column_sum_zero_of_not_mem_range col _ hl), dot_product_column_sum,
      Fintype.sum_option] at this
    change B r l₀ * c l₀ + ∑ i, B r (I i) * c (I i) = 0 at this
    rw [hc₀, mul_one] at this
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.neg_apply]
    linear_combination this
  have h_loc_19600 : ∀ l, logHeight₁ (𝒢.z.val (y l)) ≤ h := by
    intro l
    rw [hyc]
    by_cases hl : l ∈ Set.range col
    · obtain ⟨(_ | i), rfl⟩ := hl
      · change logHeight₁ (c l₀) ≤ h
        rw [hc₀, logHeight₁_one]
        exact log_height_linear_family
      · change logHeight₁ (c (I i)) ≤ h
        rw [relation_coordinate_of_det_ne_zero B I l₀ _ h_mem_2316 h_arg_14391 i]
        exact (log_height_minor_ratio_le B I _).trans h_ne_zero_85
    · rw [show c l = 0 from column_sum_zero_of_not_mem_range col _ hl, logHeight₁_zero]
      exact log_height_linear_family
  refine ⟨y, fun h0 => ?_, hrel, fun l => ⟨h_loc_8062 l, h_loc_19600 l, fun i => has_deriv_at_radial_eval i l⟩⟩
  have := congr_fun h0 l₀
  rw [hy₀] at this
  exact one_ne_zero this

end w_arith.V.number_field_polynomial_2
