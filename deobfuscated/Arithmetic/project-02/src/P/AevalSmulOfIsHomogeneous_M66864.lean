module
public import P.AevalSmulOfIsHomogeneous_M42117
public import P.FgAdjoinAndIsTranscendenceBasis_M03308
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace number_field_extension_condition_2
open MvPolynomial NumberField Module

variable {k : Type} [Field k] {r : ℕ}

private theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem homogeneous_pow_mul_variable_pow {q : MvPolynomial (Fin (r + 1)) k} {n : ℕ} (hq : q.IsHomogeneous n)
    (c N : ℕ) (b : Fin (r + 1)) (hc : 0 < c) (hN : c * q.totalDegree ≤ N) :
    (q ^ c * X b ^ (N - c * q.totalDegree)).IsHomogeneous N := by
  by_cases h0 : q = 0
  · subst h0
    rw [zero_pow hc.ne', zero_mul]
    exact isHomogeneous_zero _ _ _
  · have ht := hq.totalDegree h0
    have := (hq.pow c).mul (isHomogeneous_X_pow b (N - c * q.totalDegree))
    convert this using 1
    rw [ht] at hN ⊢
    rw [mul_comm n c]
    exact (Nat.add_sub_cancel' hN).symm

private theorem homogeneous_diagonal_law_relation {ι₁ : Type} {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    (h_loc_11455 : ∀ j, ∃ n, (exists_rational_shift_diagonal (law j o)).IsHomogeneous n) (h_le_1473 : ∀ j, (exists_rational_shift_diagonal (law j o)).totalDegree ≤ g)
    (hσ : Homogeneous_1 σ) (h_arg_13832 : ∀ i, (σ i).totalDegree ≤ g) (κ) :
    (combined_coordinate_polynomials g o law σ κ).IsHomogeneous (2 * g) := by
  rcases κ with ⟨j, b⟩ | ⟨i, l⟩
  · obtain ⟨n, hn⟩ := h_loc_11455 j
    exact homogeneous_pow_mul_variable_pow hn 2 (2 * g) b (by norm_num) (by have := h_le_1473 j; omega)
  · obtain ⟨n, hn⟩ := hσ i
    have := homogeneous_pow_mul_variable_pow hn 1 (2 * g) l one_pos (by have := h_arg_13832 i; omega)
    simpa [combined_coordinate_polynomials] using this

private theorem smooth_presentation_law_criterion (S : SmoothHomogeneousPresentation) {m : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    {ι₁ : Type} {law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hσ : Homogeneous_1 σ) (int_109 : projective_coordinate_polynomial_condition S σ) (hL : polynomial_group_law_condition S σ law) {e : Fin (S.r + 1) → S.E}
    {h_loc_18639 : Fin (S.r + 1)} (he : (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e) (he₀ : e h_loc_18639 = 1) (g : ℕ) {x : Fin (S.r + 1) → S.E}
    (hx : x ≠ 0) : ∃ κ, aeval x (combined_coordinate_polynomials g h_loc_18639 law σ κ) ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  by_cases h_loc_12867 : ∀ i, aeval x (σ i) = 0
  · obtain ⟨P, hP⟩ := int_109 x hx h_loc_12867
    have h_loc_9292 : P.power_series_evaluation_condition σ := (HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility hσ hP).2 h_loc_12867
    obtain ⟨⟨j, l', hjl⟩, hs⟩ := hL P P x x h_loc_9292 h_loc_9292 hP hP
    have h0 := hs j l' hjl
    rw [sub_self] at h0
    obtain ⟨u, hu, h_loc_5603⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image he h0
    have hg : aeval x (exists_rational_shift_diagonal (law j h_loc_18639)) = u := by
      rw [aeval_diagonal]
      have := congrFun h_loc_5603 h_loc_18639
      simpa [he₀] using this
    refine ⟨.inl (j, l), ?_⟩
    simp [combined_coordinate_polynomials, hg, hu, hl]
  · push Not at h_loc_12867
    obtain ⟨i, hi⟩ := h_loc_12867
    exact ⟨.inr (i, l), by simp [combined_coordinate_polynomials, hi, hl]⟩

private theorem indexed_law_coeff_relation {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o b : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {σ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k} {N : ℕ}
    (ha : ∑ κ, a κ * combined_coordinate_polynomials g o law σ κ = X b ^ N) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hxb : x b = 1) (hx : ∀ i, aeval x (σ i) = 0) :
    ∑ j, aeval x (weighted_norm_mul_le g o law a j) * aeval x (exists_rational_shift_diagonal (law j o)) ^ 2 = 1 := by
  have h := congrArg (aeval x) ha
  rw [map_pow, aeval_X, hxb, one_pow, map_sum, Fintype.sum_sum_type] at h
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [combined_coordinate_polynomials, map_mul, map_pow, aeval_X, hx, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    weighted_norm_mul_le, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b' _ => by ring

private theorem coordinate_substitution_identity_1 {ι₁ : Type} [Fintype ι₁] {m g : ℕ} {o : Fin (r + 1)}
    {law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) :
    ∑ l, aeval x (weighted_coordinate_polynomial_2 g o law a i l) * D (x l) =
      ∑ j, aeval x (weighted_norm_mul_le g o law a j) * coordinate_derivative (law j) o i x D := by
  simp only [weighted_coordinate_polynomial_2, coordinate_derivative, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end number_field_extension_condition_2

open MvPolynomial NumberField Module number_field_extension_condition_2 in
theorem number_field_extension_hypothesis_holds : number_field_extension_hypothesis_6 := by
  intro G G' blo_104 h_arg_4676 S g m n σ law hΛ hσ int_109 hL hg h_arg_13832 h_le_1473
  classical
  let ι₁ := Fin n × Fin (g + 1) × Fin (g + 1)
  let eq := Fintype.equivFin ι₁
  let exists_bounded_block_normal_form : Fin (Fintype.card ι₁) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    fun J l => height_condition_bihomogeneous_component (eq.symm J).2.1 (eq.symm J).2.2 (law (eq.symm J).1 l)
  have hL' : polynomial_group_law_condition S σ exists_bounded_block_normal_form := by
    have h := homogeneous_law_compatibility S hσ hL h_le_1473
    intro P Q x y hP hQ hx hy
    obtain ⟨⟨J, l, blo_104⟩, hs⟩ := h P Q x y hP hQ hx hy
    refine ⟨⟨eq J, l, by simpa [exists_bounded_block_normal_form] using blo_104⟩, fun J l blo_104 => ?_⟩
    exact hs (eq.symm J) l blo_104
  have pri_105 : ∀ J l, is_bihomogeneous (exists_bounded_block_normal_form J l) (eq.symm J).2.1 (eq.symm J).2.2 :=
    fun J l => bihomogeneous_component_is_bihomogeneous _ _ _
  obtain ⟨h_loc_18639, e, heC, he⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous (0 : S.G.FieldValuedPoint S.E)
  have he₀ : e h_loc_18639 = 1 := heC.2.1
  have h_le_2070 : ∀ J l, (exists_bounded_block_normal_form J l).totalDegree ≤ g := fun J l => by
    refine le_trans ?_ (h_le_1473 (eq.symm J).1 l)
    unfold totalDegree
    exact Finset.sup_mono (support_bihomogeneous_component_subset _ _ _)
  have h_le_5764 : ∀ J, (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)).totalDegree ≤ g := fun J => (total_degree_diagonal_le _).trans (h_le_2070 J h_loc_18639)
  let f := combined_coordinate_polynomials g h_loc_18639 exists_bounded_block_normal_form σ
  have hhom : ∀ κ, (f κ).IsHomogeneous (2 * g) :=
    homogeneous_diagonal_law_relation (fun J => ⟨_, (pri_105 J h_loc_18639).is_homogeneous_diagonal⟩) h_le_5764 hσ h_arg_13832
  have house_zero_2 : ∀ y : Fin (S.r + 1) → AlgebraicClosure S.k, (∀ κ, aeval y (f κ) = 0) → y = 0 := by
    intro y hy
    let φ : AlgebraicClosure S.k →ₐ[S.k] S.E := (IsAlgClosure.equiv S.k (AlgebraicClosure S.k) S.E).toAlgHom
    by_contra hy0
    have hx : (fun l => φ (y l)) ≠ 0 := fun h =>
      hy0 (funext fun l => φ.injective (by simpa using congrFun h l))
    obtain ⟨κ, hκ⟩ := smooth_presentation_law_criterion S hσ int_109 hL' he he₀ g hx
    apply hκ
    have h := congrArg φ (hy κ)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
    exact h
  have hcard : Fintype.card (Fin (S.r + 1)) +
      Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) + 2 * g ≤ (g + 2) ^ 4 := by
    simp only [ι₁, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : n * (g + 1) * (g + 1) * (S.r + 1) ≤ (g + 1) * (g + 1) * (g + 1) * (g + 1) := by
      gcongr <;> omega
    have h2 : m * (S.r + 1) ≤ (g + 1) * (g + 1) := by gcongr <;> omega
    nlinarith [h1, h2]
  have hC := fun b => h_arg_4676 ((g + 2) ^ 4) (2 * g) S.k (Fin (S.r + 1)) _ f hcard hhom house_zero_2 b
  choose N a ha using hC
  refine ⟨fun i b l => weighted_coordinate_polynomial_2 g h_loc_18639 exists_bounded_block_normal_form (a b) i l, ⟨fun a' i => aeval e (S.ω.c a' h_loc_18639 i), ?_⟩, ?_⟩
  · intro L _ _ _ _ o x h_loc_3064 hxo h_loc_12867
    have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
    have hW : ∀ b (y : Fin (S.r + 1) → L), y b = 1 → (∀ i, aeval y (σ i) = 0) →
        ∑ J, aeval y (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a b) J) * aeval y (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)) ^ 2 = 1 :=
      fun b y hyb h_ne_zero_35 => indexed_law_coeff_relation (ha b).1 hyb h_ne_zero_35
    refine ⟨⟨h_loc_3064, hxo, vanishing_of_presentation S hσ int_109 hx0 h_loc_12867⟩, fun D => ⟨fun a' => ?_, fun i b hxb => ?_⟩⟩
    · rw [← mul_one (S.ω.value_1 a' o x D), ← hW o x hxo h_loc_12867, Finset.mul_sum]
      simp only [Algebra.smul_def, coordinate_substitution_identity_1]
      calc ∑ J, S.ω.value_1 a' o x D * (aeval x (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a o) J) * aeval x (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)) ^ 2)
          = ∑ J, aeval x (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a o) J) * (aeval x (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)) ^ 2 * S.ω.value_1 a' o x D) :=
            Finset.sum_congr rfl fun J _ => by ring
        _ = ∑ J, aeval x (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a o) J) *
              ∑ i, algebraMap S.E L (aeval e (S.ω.c a' h_loc_18639 i)) * coordinate_derivative (exists_bounded_block_normal_form J) h_loc_18639 i x D := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [homogeneous_interpolation_of_empty_family S hΛ hσ int_109 hL' he he₀ hxo h_loc_12867 D J a']
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring
    · set y : Fin (S.r + 1) → L := fun j => x j / x b with hy
      have hyb : y b = 1 := div_self hxb
      have field_condition_of_dehomogenization_1 : y = (x b)⁻¹ • x := funext fun j => by
        show x j / x b = (x b)⁻¹ * x j
        rw [div_eq_inv_mul]
      have h_ne_zero_35 : ∀ i, aeval y (σ i) = 0 := fun i => by
        obtain ⟨d, hd⟩ := hσ i
        rw [field_condition_of_dehomogenization_1, number_field_extension_condition_2.aeval_smul_of_is_homogeneous hd, h_loc_12867 i, mul_zero]
      rw [hΛ b]
      simp only [differential_expression, Finset.notMem_empty, if_false]
      change _ = ∑ l, aeval y (weighted_coordinate_polynomial_2 g h_loc_18639 exists_bounded_block_normal_form (a b) i l) * D (y l)
      rw [coordinate_substitution_identity_1, coordinate_substitution_identity_1]
      set t := (x b)⁻¹
      let lift_residue_coordinates_2 : Fin (Fintype.card ι₁) → ℕ := fun J => ((eq.symm J).2.1 : ℕ) + (eq.symm J).2.2
      have hgy : ∀ J, aeval y (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)) = t ^ lift_residue_coordinates_2 J * aeval x (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)) := fun J => by
        rw [field_condition_of_dehomogenization_1]
        exact aeval_diagonal_smul (pri_105 J h_loc_18639) t x
      have h_loc_14388 : ∀ J, coordinate_derivative (exists_bounded_block_normal_form J) h_loc_18639 i y D = t ^ (2 * lift_residue_coordinates_2 J) * coordinate_derivative (exists_bounded_block_normal_form J) h_loc_18639 i x D := fun J => by
        rw [field_condition_of_dehomogenization_1]
        exact derivation_bihomogeneous_coordinates (pri_105 J) D h_loc_18639 i t x
      have hK := fun J J' => homogeneous_interpolation_at_point S hσ int_109 hL' he he₀ hx0 h_loc_12867 D J J' i
      have hWx := hW o x hxo h_loc_12867
      have h_loc_10029 := hW b y hyb h_ne_zero_35
      calc ∑ J, aeval x (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a o) J) * coordinate_derivative (exists_bounded_block_normal_form J) h_loc_18639 i x D
          = (∑ J, aeval x (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a o) J) * coordinate_derivative (exists_bounded_block_normal_form J) h_loc_18639 i x D) *
              ∑ J', aeval y (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a b) J') * aeval y (exists_rational_shift_diagonal (exists_bounded_block_normal_form J' h_loc_18639)) ^ 2 := by
            rw [h_loc_10029, mul_one]
        _ = (∑ J, aeval x (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a o) J) * aeval x (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)) ^ 2) *
              ∑ J', aeval y (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a b) J') * coordinate_derivative (exists_bounded_block_normal_form J') h_loc_18639 i y D := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
            rw [hgy J', h_loc_14388 J']
            linear_combination (aeval x (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a o) J) * aeval y (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a b) J') *
              t ^ (2 * lift_residue_coordinates_2 J')) * hK J J'
        _ = _ := by rw [hWx, one_mul]
  · intro i b l
    have h_le_6533 : 0 ≤ ∑ i, coeffHeight_1 (σ i) := Finset.sum_nonneg fun i _ => coeff_height_nonneg _
    have hlo_200 : 0 ≤ ∑ j, ∑ l, coeffHeight_1 (law j l) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => coeff_height_nonneg _
    have hw0 : (0 : ℝ) ≤ finrank ℚ S.k := Nat.cast_nonneg _
    obtain ⟨s, h_arg_4937⟩ : ∃ s : ℝ, s = ∑ i, coeffHeight_1 (σ i) + ∑ j, ∑ l, coeffHeight_1 (law j l) + finrank ℚ S.k :=
      ⟨_, rfl⟩
    rw [← h_arg_4937]
    have hs : (finrank ℚ S.k : ℝ) ≤ s := by linarith
    have hs0 : 0 ≤ s := hw0.trans hs
    have h_le_8597 : ∀ j l, coeffHeight_1 (law j l) ≤ (1 : ℕ) * s := fun j l => by
      have h1 : coeffHeight_1 (law j l) ≤ ∑ l, coeffHeight_1 (law j l) :=
        Finset.single_le_sum (fun l _ => coeff_height_nonneg _) (Finset.mem_univ l)
      have h2 : ∑ l, coeffHeight_1 (law j l) ≤ ∑ j, ∑ l, coeffHeight_1 (law j l) :=
        Finset.single_le_sum (f := fun j => ∑ l, coeffHeight_1 (law j l))
          (fun j _ => Finset.sum_nonneg fun l _ => coeff_height_nonneg _) (Finset.mem_univ j)
      push_cast
      linarith
    have h_le_7544 : ∀ i, coeffHeight_1 (σ i) ≤ (1 : ℕ) * s := fun i => by
      have h1 : coeffHeight_1 (σ i) ≤ ∑ i, coeffHeight_1 (σ i) :=
        Finset.single_le_sum (fun i _ => coeff_height_nonneg _) (Finset.mem_univ i)
      push_cast
      linarith
    obtain ⟨C0, analytic_geometry⟩ : ∃ C0, C0 = g + 1 + (g + 1) ^ (S.r + 1 + (S.r + 1)) := ⟨_, rfl⟩
    have h_loc_9739 : ∀ j l, number_field_polynomial_height_condition_4 C0 s (law j l) := fun j l => by
      have := polynomial_height_add_bound (h_le_1473 j l) (h_le_8597 j l) hs0
      simpa [analytic_geometry, Fintype.card_sum, Fintype.card_fin] using this
    have h_loc_10511 : ∀ i, number_field_polynomial_height_condition_4 C0 s (σ i) := fun i => by
      refine (polynomial_height_add_bound (h_arg_13832 i) (h_le_7544 i) hs0).mono ?_ hs0
      simp only [analytic_geometry, Fintype.card_fin]
      have : (g + 1) ^ (S.r + 1) ≤ (g + 1) ^ (S.r + 1 + (S.r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h_loc_21819 : ∀ J l, number_field_polynomial_height_condition_4 C0 s (exists_bounded_block_normal_form J l) := fun J l => (h_loc_9739 _ _).height_condition_bihomogeneous_component _ _
    obtain ⟨C1, integral_finset⟩ : ∃ C1, C1 = ((C0 + 1) ^ 2 + 1) ^ 2 := ⟨_, rfl⟩
    have h_le_4821 : (C0 + 1) ^ 2 ≤ C1 := by rw [integral_finset]; nlinarith
    have h_le_5168 : C0 ≤ C1 := le_trans (by nlinarith) h_le_4821
    have h_mem_842 : ∀ J, number_field_polynomial_height_condition_4 C1 s (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)) := fun J => ((h_loc_21819 J h_loc_18639).exists_rational_shift_diagonal hs).mono h_le_4821 hs0
    have hpS : ∀ J i l, number_field_polynomial_height_condition_4 C1 s (exists_rational_shift_diagonal (pderiv (Sum.inl l) (exists_bounded_block_normal_form J i))) := fun J i l => by
      have := (((h_loc_21819 J i).bounded_of_pderiv_relations hs (Sum.inl l)).exists_rational_shift_diagonal hs)
      rw [integral_finset]
      exact this.mono (by nlinarith) hs0
    have h_loc_24385 : ∀ J i, number_field_polynomial_height_condition_4 C1 s (exists_rational_shift_diagonal (exists_bounded_block_normal_form J i)) := fun J i => ((h_loc_21819 J i).exists_rational_shift_diagonal hs).mono h_le_4821 hs0
    obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ : ∃ card_common_zeros_le_of_not_dvd, card_common_zeros_le_of_not_dvd = (C1 + C1 + 1) ^ 4 := ⟨_, rfl⟩
    have h_loc_291 : C1 ≤ card_common_zeros_le_of_not_dvd := by
      rw [finite_group_eq]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    obtain ⟨vanishing_of_many_curve_points_2, matrix_geometry_identity⟩ : ∃ vanishing_of_many_curve_points_2, vanishing_of_many_curve_points_2 = 2 * (card_common_zeros_le_of_not_dvd + card_common_zeros_le_of_not_dvd) := ⟨_, rfl⟩
    have h_mem_1460 : ∀ J i l, number_field_polynomial_height_condition_4 vanishing_of_many_curve_points_2 s (specialized_coordinate_polynomial (exists_bounded_block_normal_form J) h_loc_18639 i l) := fun J i l => by
      have := ((hpS J i l).mul hs (h_mem_842 J)).fg_adjoin_and_is_transcendence_basis hs ((h_loc_24385 J i).mul hs (hpS J h_loc_18639 l))
      rw [matrix_geometry_identity, finite_group_eq]
      exact this
    obtain ⟨exists_small_kernel_vector_3, submodule_geometry_eq⟩ : ∃ exists_small_kernel_vector_3, exists_small_kernel_vector_3 = card_common_zeros_le_of_not_dvd + 2 * g := ⟨_, rfl⟩
    have bracket_cartan_lowering : ∀ κ, number_field_polynomial_height_condition_4 exists_small_kernel_vector_3 s (f κ) := by
      rintro (⟨J, b'⟩ | ⟨i', l'⟩)
      · have h := ((h_mem_842 J).mul hs (h_mem_842 J)).filtered_taylor_mul_var_pow b' (2 * g - 2 * (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)).totalDegree) hs0
        rw [← pow_two, mul_comm (X b' ^ _) _, ← finite_group_eq] at h
        exact h.mono (C' := exists_small_kernel_vector_3) (by rw [submodule_geometry_eq]; omega) hs0
      · have h := (h_loc_10511 i').filtered_taylor_mul_var_pow l' (2 * g - (σ i').totalDegree) hs0
        rw [mul_comm (X l' ^ _) _] at h
        exact h.mono (C' := exists_small_kernel_vector_3) (by rw [submodule_geometry_eq]; have := h_le_5168.trans h_loc_291; omega) hs0
    obtain ⟨K, hK⟩ : ∃ K,
        K = Fintype.card ((Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1))) := ⟨_, rfl⟩
    have h_loc_514 : ∑ κ, coeffHeight_1 (f κ) + finrank ℚ S.k ≤ ((K * exists_small_kernel_vector_3 + 1 : ℕ) : ℝ) * s := by
      have h1 : ∑ κ, coeffHeight_1 (f κ) ≤
          ∑ _κ : (Fin (Fintype.card ι₁) × Fin (S.r + 1)) ⊕ (Fin m × Fin (S.r + 1)), (exists_small_kernel_vector_3 : ℝ) * s :=
        Finset.sum_le_sum fun κ _ => (bracket_cartan_lowering κ).2.2
      rw [Finset.sum_const, Finset.card_univ, ← hK, nsmul_eq_mul] at h1
      have h2 : ((K * exists_small_kernel_vector_3 + 1 : ℕ) : ℝ) * s = (K : ℝ) * ((exists_small_kernel_vector_3 : ℝ) * s) + s := by push_cast; ring
      rw [h2]
      linarith
    obtain ⟨padic_field_derivation, hD0⟩ : ∃ padic_field_derivation, padic_field_derivation = G ((g + 2) ^ 4) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = padic_field_derivation * (K * exists_small_kernel_vector_3 + 1) := ⟨_, rfl⟩
    obtain ⟨curve_point_bound_3, submodule_geometry⟩ : ∃ curve_point_bound_3, curve_point_bound_3 = padic_field_derivation + H + (padic_field_derivation + 1) ^ (S.r + 1) := ⟨_, rfl⟩
    have haS : ∀ b κ, number_field_polynomial_height_condition_4 curve_point_bound_3 s (a b κ) := fun b κ => by
      obtain ⟨hd, hh⟩ := (ha b).2 κ
      have hh' : coeffHeight_1 (a b κ) ≤ (H : ℝ) * s := by
        calc coeffHeight_1 (a b κ) ≤ G ((g + 2) ^ 4) * (∑ κ, coeffHeight_1 (f κ) + finrank ℚ S.k) := hh
          _ ≤ G ((g + 2) ^ 4) * (((K * exists_small_kernel_vector_3 + 1 : ℕ) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left h_loc_514 (Nat.cast_nonneg _)
          _ = (H : ℝ) * s := by rw [hH, hD0]; push_cast; ring
      have := polynomial_height_add_bound (hd.trans hD0.symm.le) hh' hs0
      rw [submodule_geometry]
      simpa [Fintype.card_fin] using this
    obtain ⟨degree_bound_of_mem_box_1, h_le_2747⟩ : ∃ degree_bound_of_mem_box_1, degree_bound_of_mem_box_1 = 2 * (S.r + 1 + 1) ^ 2 * (curve_point_bound_3 + 2 * g) := ⟨_, rfl⟩
    have h_loc_23872 : ∀ b J, number_field_polynomial_height_condition_4 degree_bound_of_mem_box_1 s (weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a b) J) := fun b J => by
      have := number_field_polynomial_height_condition_4.pol_100 hs Finset.univ
        (f := fun b' => a b (.inl (J, b')) * X b' ^ (2 * g - 2 * (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)).totalDegree)) (C := curve_point_bound_3 + 2 * g)
        fun b' _ => by
          have h := (haS b (.inl (J, b'))).filtered_taylor_mul_var_pow b' (2 * g - 2 * (exists_rational_shift_diagonal (exists_bounded_block_normal_form J h_loc_18639)).totalDegree) hs0
          rw [mul_comm (X b' ^ _) _] at h
          exact h.mono (C' := curve_point_bound_3 + 2 * g) (by omega) hs0
      rw [Finset.card_univ, Fintype.card_fin, ← h_le_2747] at this
      exact this
    obtain ⟨exists_small_irreducible_factor_set_1, h_loc_21658⟩ : ∃ exists_small_irreducible_factor_set_1, exists_small_irreducible_factor_set_1 = (degree_bound_of_mem_box_1 + vanishing_of_many_curve_points_2 + 1) ^ 4 := ⟨_, rfl⟩
    obtain ⟨curve_critical_locus_bound, h_loc_1703⟩ : ∃ curve_critical_locus_bound, curve_critical_locus_bound = 2 * (Fintype.card ι₁ + 1) ^ 2 * exists_small_irreducible_factor_set_1 := ⟨_, rfl⟩
    have bra_100 : number_field_polynomial_height_condition_4 curve_critical_locus_bound s (weighted_coordinate_polynomial_2 g h_loc_18639 exists_bounded_block_normal_form (a b) i l) := by
      have := number_field_polynomial_height_condition_4.pol_100 hs Finset.univ
        (f := fun J => weighted_norm_mul_le g h_loc_18639 exists_bounded_block_normal_form (a b) J * specialized_coordinate_polynomial (exists_bounded_block_normal_form J) h_loc_18639 i l) (C := exists_small_irreducible_factor_set_1) fun J _ => by
          rw [h_loc_21658]
          exact (h_loc_23872 b J).mul hs (h_mem_1460 J i l)
      rw [Finset.card_univ, Fintype.card_fin, ← h_loc_1703] at this
      exact this
    have hbound : curve_critical_locus_bound ≤ G' g := by
      have hG := blo_104.1
      have exists_square_decomposition_of_quartic : ∀ {x}, x ≤ g → x ≤ G^[2] g := fun hx => hx.trans (hG.le_iterate_of_growth 2 g)
      have c2 : ∀ {x}, x ≤ 1000 → x ≤ G^[2] g := fun hx => hx.trans (hG.thousand_le_majorant g)
      have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
      have c : ∀ {x} j, x ≤ 1000 → 2 ≤ j → x ≤ G^[j] g := fun j hx hj => up (c2 hx) hj
      have e1 : g + 1 ≤ G^[3] g := hG.lev_100 (exists_square_decomposition_of_quartic le_rfl) (c2 (by norm_num))
      have eval_append_rename_right : S.r + 1 ≤ G^[3] g := hG.lev_100 (exists_square_decomposition_of_quartic (by omega)) (c2 (by norm_num))
      have e2 : S.r + 1 + (S.r + 1) ≤ G^[4] g := hG.lev_100 eval_append_rename_right eval_append_rename_right
      have spe_100 : (g + 1) ^ (S.r + 1 + (S.r + 1)) ≤ G^[5] g := hG.pow_le_span_bounded_monomials (up e1 (by norm_num)) e2
      have finite_prime_condition_of_max_valuation_diff : C0 ≤ G^[6] g := by
        rw [analytic_geometry]
        exact hG.lev_100 (up e1 (by norm_num)) spe_100
      have integral_polynomial_hypothesis_of_aux_conditions : C1 ≤ G^[10] g := by
        rw [integral_finset]
        have a1 : C0 + 1 ≤ G^[7] g := hG.lev_100 finite_prime_condition_of_max_valuation_diff (c 6 (by norm_num) (by norm_num))
        have a2 : (C0 + 1) ^ 2 ≤ G^[8] g := hG.pow_le_span_bounded_monomials a1 (c 7 (by norm_num) (by norm_num))
        have a3 : (C0 + 1) ^ 2 + 1 ≤ G^[9] g := hG.lev_100 a2 (c 8 (by norm_num) (by norm_num))
        exact hG.pow_le_span_bounded_monomials a3 (c 9 (by norm_num) (by norm_num))
      have eval_zero_combination_eq_sq : card_common_zeros_le_of_not_dvd ≤ G^[13] g := by
        rw [finite_group_eq]
        have a1 : C1 + C1 ≤ G^[11] g := hG.lev_100 integral_polynomial_hypothesis_of_aux_conditions integral_polynomial_hypothesis_of_aux_conditions
        have a2 : C1 + C1 + 1 ≤ G^[12] g := hG.lev_100 a1 (c 11 (by norm_num) (by norm_num))
        exact hG.pow_le_span_bounded_monomials a2 (c 12 (by norm_num) (by norm_num))
      have h_loc_14860 : vanishing_of_many_curve_points_2 ≤ G^[15] g := by
        rw [matrix_geometry_identity]
        exact hG.mat_101 (c 14 (by norm_num) (by norm_num)) (hG.lev_100 eval_zero_combination_eq_sq eval_zero_combination_eq_sq)
      have eg : 2 * g ≤ G^[3] g := hG.mat_101 (c2 (by norm_num)) (exists_square_decomposition_of_quartic le_rfl)
      have differential_control_of_integrality : exists_small_kernel_vector_3 ≤ G^[14] g := by
        rw [submodule_geometry_eq]
        exact hG.lev_100 eval_zero_combination_eq_sq (up eg (by norm_num))
      have component_mul_projection_apply : (g + 2) ^ 4 ≤ G^[4] g :=
        hG.pow_le_span_bounded_monomials (hG.lev_100 (exists_square_decomposition_of_quartic le_rfl) (c2 (by norm_num))) (c 3 (by norm_num) (by norm_num))
      have hKP : K ≤ (g + 2) ^ 4 := by
        have h := hcard
        rw [← hK] at h
        exact le_trans (Nat.le_add_left K _) (le_trans (Nat.le_add_right _ (2 * g)) h)
      have field_condition_of_matrix_valuation : K ≤ G^[4] g := hKP.trans component_mul_projection_apply
      have frame_sub_ne_zero : padic_field_derivation ≤ G^[5] g := by
        rw [hD0]
        exact hG.apply_le_iterate_succ component_mul_projection_apply
      have h_loc_8636 : H ≤ G^[17] g := by
        rw [hH]
        have a1 : K * exists_small_kernel_vector_3 ≤ G^[15] g := hG.mat_101 (up field_condition_of_matrix_valuation (by norm_num)) differential_control_of_integrality
        have a2 : K * exists_small_kernel_vector_3 + 1 ≤ G^[16] g := hG.lev_100 a1 (c 15 (by norm_num) (by norm_num))
        exact hG.mat_101 (up frame_sub_ne_zero (by norm_num)) a2
      have h_loc_20796 : curve_point_bound_3 ≤ G^[19] g := by
        rw [submodule_geometry]
        have a1 : padic_field_derivation + H ≤ G^[18] g := hG.lev_100 (up frame_sub_ne_zero (by norm_num)) h_loc_8636
        have a2 : padic_field_derivation + 1 ≤ G^[6] g := hG.lev_100 frame_sub_ne_zero (c 5 (by norm_num) (by norm_num))
        have a3 : (padic_field_derivation + 1) ^ (S.r + 1) ≤ G^[7] g := hG.pow_le_span_bounded_monomials a2 (up eval_append_rename_right (by norm_num))
        exact hG.lev_100 a1 (up a3 (by norm_num))
      have h_loc_12645 : degree_bound_of_mem_box_1 ≤ G^[21] g := by
        rw [h_le_2747]
        have a1 : curve_point_bound_3 + 2 * g ≤ G^[20] g := hG.lev_100 h_loc_20796 (up eg (by norm_num))
        have a2 : S.r + 1 + 1 ≤ G^[4] g := hG.lev_100 eval_append_rename_right (c 3 (by norm_num) (by norm_num))
        have a3 : (S.r + 1 + 1) ^ 2 ≤ G^[5] g := hG.pow_le_span_bounded_monomials a2 (c 4 (by norm_num) (by norm_num))
        have le_one_sub_inv_mul : 2 * (S.r + 1 + 1) ^ 2 ≤ G^[6] g := hG.mat_101 (c 5 (by norm_num) (by norm_num)) a3
        exact hG.mat_101 (up le_one_sub_inv_mul (by norm_num)) a1
      have hle_104 : exists_small_irreducible_factor_set_1 ≤ G^[24] g := by
        rw [h_loc_21658]
        have a1 : degree_bound_of_mem_box_1 + vanishing_of_many_curve_points_2 ≤ G^[22] g := hG.lev_100 h_loc_12645 (up h_loc_14860 (by norm_num))
        have a2 : degree_bound_of_mem_box_1 + vanishing_of_many_curve_points_2 + 1 ≤ G^[23] g := hG.lev_100 a1 (c 22 (by norm_num) (by norm_num))
        exact hG.pow_le_span_bounded_monomials a2 (c 23 (by norm_num) (by norm_num))
      have analytic_extension_condition_14 : Fintype.card ι₁ ≤ K := by
        rw [hK]
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
      have h_loc_2938 : curve_critical_locus_bound ≤ G^[25] g := by
        rw [h_loc_1703]
        have a1 : Fintype.card ι₁ + 1 ≤ G^[5] g := hG.lev_100 (analytic_extension_condition_14.trans field_condition_of_matrix_valuation) (c 4 (by norm_num) (by norm_num))
        have a2 : (Fintype.card ι₁ + 1) ^ 2 ≤ G^[6] g := hG.pow_le_span_bounded_monomials a1 (c 5 (by norm_num) (by norm_num))
        have a3 : 2 * (Fintype.card ι₁ + 1) ^ 2 ≤ G^[7] g := hG.mat_101 (c 6 (by norm_num) (by norm_num)) a2
        exact hG.mat_101 (up a3 (by norm_num)) hle_104
      exact blo_104.lift.le h_loc_2938 (by norm_num)
    exact ⟨bra_100.1.trans hbound, bra_100.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) hs0)⟩

end Corollaries_1.LogCotangent_1
