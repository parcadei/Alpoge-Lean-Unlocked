module
public import P.MvPolynomialMulBoundedAdd_M47913
public import P.VecMulAdjugateMulEqDetSmul_M57949
public import P.PolynomialBoundCondition_M15328

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2

open MvPolynomial Matrix w_arith.V.EffectiveForm_1 NumberField Height Module Fintype

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) {τ : Type} [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ}
  (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

def minor_polynomial (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => coordinate_relation_polynomial 𝓗 a₀ (col b).1 (I a) (col b).2).det

theorem aeval_minor_polynomial {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (I : Fin k → 𝓗.E) :
    aeval (eval_cone_base x v) (minor_polynomial 𝓗 a₀ col I) =
      factorial_smul_alternating_expansion (fun e (q : τ × 𝓗.E) => 𝓗.conjugate_dual_list_criterion x a₀ (v q.1) e q.2) col I := by
  have h := RingHom.map_det (aeval (eval_cone_base x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] S).toRingHom
    (Matrix.of fun a b => coordinate_relation_polynomial 𝓗 a₀ (col b).1 (I a) (col b).2)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [minor_polynomial, h, factorial_smul_alternating_expansion]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, frame_coordinate_relation]

theorem aeval_indexed_polynomial_family {K : Type} [CommRing K] (x : 𝒞.θ ⊕ 𝒞.η → K) (v : τ → 𝒞.θ ⊕ 𝒞.η → K)
    (I : Fin k → 𝓗.E) : aeval (eval_cone_base x v) (indexed_polynomial_family 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
      (complementary_minor_entry (fun j q => aeval (eval_cone_base x v) (variable_substitution_1 𝓗 a₀ E₀ j q)) col σ)
      (fun i j => 𝓗.exists_torsion_scalar_translate x E₀ (I i) j) a (σ b)).det := by
  have h := RingHom.map_det (aeval (eval_cone_base x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom
    (Matrix.of fun a b => Sum.elim (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ)
      (fun i => one_or_variable_of_coordinate 𝓗 E₀ (I i)) a (σ b))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [indexed_polynomial_family, h]
  congr 1
  ext a b
  rcases a with i | i
  · simp [RingHom.mapMatrix_apply, minor_entry_specialization]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, one_or_variable_of_coordinate,
      ConePolynomialSystem.exists_torsion_scalar_translate, RingHom.coe_coe, aeval_rename]
    rfl

theorem derivation_gives_homogeneous_opposite_map {K : Type} [Field K] [CharZero K] (w : 𝒞.θ ⊕ 𝒞.η → K) (hw : ∀ G ∈ 𝒞.I, aeval w G = 0)
    (D : Derivation ℚ K K) : ConePolynomialSystem.HomogeneousOppositeMap 𝒞 w fun l => D (w l) := by
  intro G hG
  have h := w_arith.V.ValuationIntegralityCriterion.Fra_100.derivation_mv_polynomial_aeval D w G
  rw [hw G hG, map_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq τ] in
theorem card_base_le_iterated_bound {G : ℕ → ℕ} (hG : Num_100 G) {s : ℕ} [Fintype τ] (hs : card (𝒞.θ ⊕ 𝒞.η) ≤ s)
    (hτ : card τ ≤ s) : card (Base 𝒞 τ) ≤ G^[2] s := by
  rw [Fintype.card_sum, Fintype.card_prod]
  exact hG.lev_100 (i := 1) (hs.trans (hG.le_iterate_of_growth 1 s)) (hG.mat_101 (i := 0) hτ hs)

theorem card_variants_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {s : ℕ} (hS : 𝓗.Sized_1 s) (hk : k ≤ g) :
    card (Variants_1 𝓗 k) ≤ G^[5] s := by
  obtain ⟨hθ, -, hΦ, hE, hg, -⟩ := elliptic_relation_descent hS
  have hr : g - k ≤ s := (Nat.sub_le g k).trans hg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]
  have h1 : (g - k) * g ≤ G^[1] s := hG.mat_101 (i := 0) hr hg
  have h2 : card 𝓗.E ^ k ≤ G^[1] s := hG.pow_le_span_bounded_monomials (i := 0) hE (hk.trans hg)
  have h3 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
    hG.mat_101 (i := 1) (hG.pow_le_span_bounded_monomials (i := 0) hE hg) (hΦ.trans (hG.le_iterate_of_growth 1 s))
  have h4 : card 𝒞.θ + 1 ≤ G^[2] s :=
    hG.up (i := 1) (by have := hG.weight_lt_of_boundary_bound s; rw [Function.iterate_one]; omega) (by norm_num)
  have abv_100 : card 𝓗.E ^ k + (card 𝓗.E ^ g * card 𝒞.Φ + (card 𝒞.θ + 1)) ≤ G^[4] s :=
    hG.lev_100 (hG.up h2 (by norm_num)) (hG.lev_100 h3 h4)
  exact hG.lev_100 (hG.up h1 (by norm_num)) abv_100

theorem cone_polynomial_condition_of_differentiability (hSK : polynomial_minor_condition) (analytic_differentiability_3 : polynomial_elimination_condition_18) : cone_polynomial_condition_2 := by
  intro h_loc_20812 G G' hL hT h_mem_505 s g b k 𝒞 𝓗 E _ _ F _ _ w a₀ T aev_100 x v E₀ col hS h_loc_2020 hbs h_arg_824 hF h_loc_8050 h_arg_7265 hD h_loc_18103
    h_arg_14714
  intro π
  have hG : Num_100 G := hL.1
  obtain ⟨h_arg_5863, h_loc_22492, -, -, -, -, h_loc_22093, h_loc_1631, h_loc_23042, -⟩ := hT.1.1
  obtain ⟨hθs, h_loc_22427, hΦs, h_mem_2178, hgs, h_arg_13478⟩ := elliptic_relation_descent hS
  have h_mem_2368 : card E.τ ≤ s := h_loc_8050.pro_100.1
  set W₀ : Base 𝒞 E.τ → E.K := eval_cone_base w fun t l => aev_100 t (w l) with h_loc_19809
  set X₀ : Base 𝒞 E.τ → F := eval_cone_base x v with h_le_5730
  have hspec : Specialises_1 W₀ X₀ := h_loc_8050.derivation_minor_specialises
  have hme_109 : ∀ t, w (.inl (T t)) = E.y t := fun t => congrFun h_loc_8050.free t
  set P := aeval w (𝓗.D E₀) with h_loc_20177
  set A : Fin g → E.τ × 𝓗.E → E.K := fun j q => aeval W₀ (variable_substitution_1 𝓗 a₀ E₀ j q) with h_arg_14139
  set C : 𝓗.E → Fin g → E.K := fun e j => 𝓗.exists_torsion_scalar_translate w E₀ e j with h_loc_13171
  obtain ⟨-, hL2, -, exponential_coordinates⟩ := h_loc_2020 E.K w h_arg_7265
  have hA : ∀ j q, A j q = 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 q.1 (w l)) (E₀ j) q.2 :=
    fun j q => frame_coordinate_relation 𝓗 w _ a₀ q.1 (E₀ j) q.2
  have h_loc_7251 : ∀ e (q : E.τ × 𝓗.E), 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 q.1 (w l)) e q.2 = P⁻¹ * ∑ j, C e j * A j q := by
    intro e q
    rw [eq_inv_mul_iff_mul_eq₀ hD]
    simp only [hA, h_loc_13171]
    exact (exponential_coordinates _ (derivation_gives_homogeneous_opposite_map w h_arg_7265.1 (aev_100 q.1)) a₀ e q.2).2.2 E₀
  have hdiag : ∀ i j, C (E₀ i) j = if i = j then P else 0 := by
    intro i j
    split_ifs with h
    · subst h
      simp [h_loc_13171, ConePolynomialSystem.exists_torsion_scalar_translate, h_loc_20177]
    · exact hL2 E₀ i j h
  have h_loc_18255 : independent_columns (fun e q => P⁻¹ * ∑ j, C e j * A j q) col := by
    have h : (fun e q => P⁻¹ * ∑ j, C e j * A j q) =
        fun e (q : E.τ × 𝓗.E) => 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 q.1 (w l)) e q.2 :=
      funext fun e => funext fun q => (h_loc_7251 e q).symm
    rw [h]
    exact h_arg_14714
  obtain ⟨hk, σ, hμ, exists_det_difference_representation, local_valuation_transfer_of_variable_family⟩ := hSK E.K (E.τ × 𝓗.E) 𝓗.E g k A C E₀ P col hD hdiag h_loc_18255
  have hG' : ∀ n ≤ 99, G^[n] s ≤ G' s := fun n hn => (hG.iterate_le_size_add_mul hn le_rfl).trans (hL.2 s)
  have h_loc_20796 : G (G^[11] s) = G^[12] s := (Function.iterate_succ_apply' G 11 s).symm
  have h_loc_14836 : ∀ c : 𝒞.θ, ∃ Q : MvPolynomial (Option E.τ) ℤ, Bounded_1 (G s) Q ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) Q = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none Q) ≠ 0 :=
    fun c => h_loc_22093 E s (w (.inl c)) (h_loc_8050.pro_100.2.2 (.inl c))
  choose projections_preserve_neg_eigenspace h_arg_5691 h_arg_518 h_arg_8317 using h_loc_14836
  obtain ⟨α, hα⟩ := h_arg_7265.2
  obtain ⟨f, hf⟩ := h_loc_18103
  have hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hα.ne_zero hf) hD
  have hμ' : aeval W₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) ≠ 0 := by
    have h : aeval W₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) = (selected_minor A col σ).det := selected_minor_det_specialization 𝓗 a₀ E₀ col σ W₀
    rw [h]
    exact hμ
  have h_loc_19213 : ∀ i q, ∑ j, aeval W₀ (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j) *
      aeval W₀ (variable_substitution_1 𝓗 a₀ E₀ j q) = 0 := by
    intro i q
    have h : ∀ j, aeval W₀ (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j) = complementary_minor_entry A col σ i j :=
      fun j => minor_entry_specialization 𝓗 a₀ E₀ col σ W₀ i j
    simp only [h]
    exact exists_det_difference_representation i q
  set w₁ := extend_base_weights 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f W₀ with hw₁
  have hden : ∀ j, aeval W₀ (weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j) ≠ 0 := by
    rintro (⟨i, j⟩ | I | q | c | u)
    · exact hμ'
    · simp only [weighted_chart_substitution, map_mul, map_pow]
      refine mul_ne_zero (pow_ne_zero _ hμ') (pow_ne_zero _ ?_)
      rw [aeval_rename]
      exact hD
    · simp [weighted_chart_substitution]
    · simp only [weighted_chart_substitution]
      rw [aeval_rename]
      have hF : (W₀ ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact hme_109 t
      rw [hF]
      exact h_arg_8317 c
    · simp only [weighted_chart_substitution]
      rw [aeval_rename]
      exact hunit
  have hbase : ∀ l, Alg_102 (G^[2] s) E.y (W₀ l) := by
    rintro (l | ⟨t, l⟩)
    · exact alg_111 (h_loc_8050.pro_100.2.2 l) (hG.le_iterate_of_growth 2 s)
    · have has_deriv_at_radial_eval : E.Inv_100 (G s) fun i => aev_100 t (E.y i) := by
        refine ⟨h_mem_2368.trans (hG.le_iterate_of_growth 1 s), h_mem_2368.trans (hG.le_iterate_of_growth 1 s), fun i => ?_⟩
        have h := (h_arg_5863 E s _ _ (h_loc_8050.pro_100.2.2 l) (h_loc_8050.pro_100.2.2 l)).2.2.2.2.2 (if t = i then 1 else 0)
          (by split_ifs <;> simp [Nat.one_le_two_pow])
        show Alg_102 (G s) E.y (aev_100 t (E.y i))
        rw [h_loc_8050.dual]
        split_ifs at h ⊢ <;> simpa using h
      exact h_loc_1631 E (G s) (aev_100 t) (w l) has_deriv_at_radial_eval (alg_111 (h_loc_8050.pro_100.2.2 l) (hG.le_iterate_of_growth 1 s))
  have h_loc_3638 : ∀ l, Alg_102 (G^[10] s) E.y (w₁ l) := by
    rintro (l | j)
    · exact alg_111 (hbase l) (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
    · have h := (h_loc_22492 E (G^[9] s) (Base 𝒞 E.τ)).1 W₀ (w₁ (.inr j))
        (fun l => alg_111 (hbase l) (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
        ⟨indexed_auxiliary_polynomial 𝓗 a₀ E₀ col σ j, weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j, bounded_mul_prod_erase hG hS a₀ E₀ col σ hk j,
          bounded_variant_polynomial hG hS a₀ E₀ col σ T projections_preserve_neg_eigenspace α f hk h_arg_5691 j, hden j, by
            simp only [hw₁, extend_base_weights, Sum.elim_inr]
            field_simp [hden j]⟩
      rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply']
      exact h
  set WeightedColumnData : E.τ → Base 𝒞 E.τ := fun t => .inl (.inl (T t)) with hle_123
  have h_loc_2078 : W₀ ∘ WeightedColumnData = E.y := funext hme_109
  set exists_mvpolynomial_of_bivariate := base_relation_polynomial 𝓗 a₀ E₀ col σ * rename Sum.inl (𝓗.D E₀) * ∏ j, weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j
    with h_arg_2981
  have h_loc_16671 : Bounded_1 (G^[11] s) exists_mvpolynomial_of_bivariate := by
    have h1 : Bounded_1 (G^[4] s + s + (Finset.univ : Finset (Variants_1 𝓗 k)).card * G^[9] s) exists_mvpolynomial_of_bivariate :=
      mv_polynomial_mul_bounded_add (mv_polynomial_mul_bounded_add (base_relation_bounded hG hS a₀ E₀ col σ hk) (bounded_rename_of_le (hS.filtered_piece_le_homogeneous_image.2.1 E₀) _))
        (bounded_finset_prod Finset.univ _ fun j _ => bounded_variant_polynomial hG hS a₀ E₀ col σ T projections_preserve_neg_eigenspace α f hk h_arg_5691 j)
    refine effective_form_bound_mono h1 ?_
    rw [Finset.card_univ]
    have hc := card_variants_le_iterate 𝓗 hG hS hk
    have h2 : card (Variants_1 𝓗 k) * G^[9] s ≤ G^[10] s := hG.mat_101 (hG.up hc (by norm_num)) le_rfl
    have h3 : G^[4] s + s ≤ G^[10] s := hG.up (hG.lev_100 (i := 4) le_rfl (hG.le_iterate_of_growth 4 s)) (by norm_num)
    exact hG.lev_100 h3 h2
  have log_height_linear_family : aeval W₀ exists_mvpolynomial_of_bivariate ≠ 0 := by
    rw [h_arg_2981, map_mul, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hμ' ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => hden j)
    rw [aeval_rename]
    exact hD
  obtain ⟨H, h_ne_zero_173, h_le_2196, h_loc_9833⟩ := h_loc_23042 E (G^[11] s) (Base 𝒞 E.τ) W₀ WeightedColumnData exists_mvpolynomial_of_bivariate h_loc_2078
    (fun l => alg_111 (hbase l) (hG.iterate_le_size_add_mul (by norm_num) le_rfl)) h_loc_16671 log_height_linear_family
  by_cases hx : aeval X₀ exists_mvpolynomial_of_bivariate = 0
  · left
    refine ⟨H, h_ne_zero_173, effective_form_bound_mono h_le_2196 ?_, h_loc_9833 F X₀ hspec hx⟩
    rw [h_loc_20796]
    exact hG' 12 (by norm_num)
  have hx' : aeval X₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) * aeval X₀ (rename Sum.inl (𝓗.D E₀)) *
      ∏ j, aeval X₀ (weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j) ≠ 0 := by
    have h := hx
    rw [h_arg_2981, map_mul, map_mul, map_prod] at h
    exact h
  have h_ne_zero_379 : aeval X₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx')
  have hPx : aeval x (𝓗.D E₀) ≠ 0 := by
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hx')
    rw [aeval_rename] at h
    exact h
  have h_ne_zero_777 : ∀ j, aeval X₀ (weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx') j (Finset.mem_univ j)
  have hWx : aeval x (𝒞.W f) ≠ 0 := by
    have h := h_ne_zero_777 (.inr (.inr (.inr (.inr ()))))
    change aeval X₀ (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) ≠ 0 at h
    rw [aeval_rename, map_mul, map_mul] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  set x' : Base 𝒞 E.τ ⊕ Variants_1 𝓗 k → F :=
    Sum.elim X₀ fun j => aeval X₀ (indexed_auxiliary_polynomial 𝓗 a₀ E₀ col σ j) / aeval X₀ (weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j) with h_arg_9439
  have h_loc_12067 : Specialises_1 w₁ x' :=
    analytic_differentiability_3 (Base 𝒞 E.τ) (Variants_1 𝓗 k) E.K F W₀ X₀ (indexed_auxiliary_polynomial 𝓗 a₀ E₀ col σ) (weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f) hspec hden h_ne_zero_777
  have h_loc_7922 : (Matrix.of fun a b => ∑ j, C (E₀ (σ (.inr a))) j * A j (col b)) = P • selected_minor A col σ := by
    ext a b
    simp [hdiag, selected_minor]
  have hN₀ : (Matrix.of fun a b => Sum.elim (complementary_minor_entry A col σ) (fun i => C (E₀ (σ (.inr i)))) a (σ b)).det =
      (selected_minor A col σ).det ^ (g - k) * P ^ k := by
    have h := local_valuation_transfer_of_variable_family (E₀ ∘ σ ∘ .inr)
    simp only [Function.comp_apply] at h
    rw [h_loc_7922, det_smul, Fintype.card_fin] at h
    apply mul_left_cancel₀ hμ
    rw [← h]
    ring
  have h_loc_13247 : ∀ I, aeval W₀ (indexed_polynomial_family 𝓗 a₀ E₀ col σ I) =
      (Matrix.of fun a b => Sum.elim (complementary_minor_entry A col σ) (fun i => C (I i)) a (σ b)).det :=
    fun I => aeval_indexed_polynomial_family 𝓗 a₀ E₀ col σ w (fun t l => aev_100 t (w l)) I
  have h_loc_19122 : aeval W₀ (rename Sum.inl (𝓗.D E₀)) = P := by
    rw [aeval_rename]
    rfl
  have h_loc_7493 : aeval W₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) = (selected_minor A col σ).det :=
    selected_minor_det_specialization 𝓗 a₀ E₀ col σ W₀
  let Λ := derivation_minor_term 𝓗 E w aev_100 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f h_arg_7265 h_loc_8050.one hme_109 h_loc_8050.dual hD hμ' h_loc_19213 hunit
    fun c => ⟨h_arg_518 c, h_arg_8317 c⟩
  have analytic_condition_12 := h_loc_20812 𝒞 g (g - k) k b s 𝓗 σ (Base 𝒞 E.τ ⊕ Variants_1 𝓗 k) E.K E.τ w₁ Λ h_loc_2020 h_arg_824
  have h_loc_13136 : Λ.u = fun I => (.inr (.inr (.inl I)) : Base 𝒞 E.τ ⊕ Variants_1 𝓗 k) := rfl
  have h_loc_13958 : ∀ j, w₁ (.inr j) = aeval W₀ (indexed_auxiliary_polynomial 𝓗 a₀ E₀ col σ j) / aeval W₀ (weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j) :=
    fun j => rfl
  have hu : w₁ ∘ Λ.u ≠ 0 := by
    intro h
    have h0 : w₁ (Λ.u (E₀ ∘ σ ∘ .inr)) = 0 := congrFun h (E₀ ∘ σ ∘ .inr)
    rw [h_loc_13136] at h0
    dsimp only at h0
    rw [h_loc_13958] at h0
    change aeval W₀ (rename Sum.inl (𝓗.D E₀) * indexed_polynomial_family 𝓗 a₀ E₀ col σ (E₀ ∘ σ ∘ .inr)) /
      aeval W₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = 0 at h0
    rw [map_mul, map_mul, map_pow, map_pow, h_loc_19122, h_loc_7493, h_loc_13247] at h0
    simp only [Function.comp_apply] at h0
    rw [hN₀] at h0
    have eva_108 : (selected_minor A col σ).det ^ (g - k) * P ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ hD)
    rw [mul_div_assoc, div_self eva_108, mul_one] at h0
    exact hD h0
  have wed_100 : w₁ ∘ Λ.target ≠ 0 := by
    intro h
    have h0 := congrFun h (E₀, f)
    change aeval W₀ (rename Sum.inl (𝓗.D E₀ * 𝒞.W f ^ (g - k))) / aeval W₀ 1 = 0 at h0
    rw [map_one, div_one, aeval_rename, map_mul, map_pow] at h0
    exact mul_ne_zero hD (pow_ne_zero _ hf) h0
  have h_le_37 : card (𝒞.θ ⊕ 𝒞.η) ≤ s := by
    have h := hS.deg_101
    omega
  have map_product_le_add_degree_1 : E.Inv_100 (G^[11] s) w₁ := by
    refine ⟨h_mem_2368.trans (hG.le_iterate_of_growth 11 s), ?_, fun l => alg_111 (h_loc_3638 l) (hG.iterate_le_size_add_mul (by norm_num) le_rfl)⟩
    rw [Fintype.card_sum]
    have abv_100 : card (Base 𝒞 E.τ) + card (Variants_1 𝓗 k) ≤ G^[6] s :=
      hG.lev_100 (hG.up (card_base_le_iterated_bound hG h_le_37 h_mem_2368) (by norm_num : 2 ≤ 5)) (card_variants_le_iterate 𝓗 hG hS hk)
    exact hG.up abv_100 (by norm_num : 6 ≤ 11)
  have h_loc_20486 : card 𝒞.θ + card (Fin k → 𝓗.E) + card ((Fin g → 𝓗.E) × 𝒞.Φ) + (g - k) * (𝒞.k₁ + 1) +
      (g - k) * b ≤ G^[11] s := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hr : g - k ≤ s := (Nat.sub_le g k).trans hgs
    have h1 : card 𝓗.E ^ k ≤ G^[2] s := hG.up (hG.pow_le_span_bounded_monomials (i := 0) h_mem_2178 (hk.trans hgs)) (by norm_num)
    have h2 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
      hG.mat_101 (i := 1) (hG.pow_le_span_bounded_monomials (i := 0) h_mem_2178 hgs) (hΦs.trans (hG.le_iterate_of_growth 1 s))
    have h3 : (g - k) * (𝒞.k₁ + 1) ≤ G^[2] s :=
      hG.mat_101 (i := 1) (hr.trans (hG.le_iterate_of_growth 1 s)) (by have := hG.weight_lt_of_boundary_bound s; rw [Function.iterate_one]; omega)
    have h4 : (g - k) * b ≤ G^[2] s := hG.up (hG.mat_101 (i := 0) hr hbs) (by norm_num)
    have h0 : card 𝒞.θ ≤ G^[2] s := hθs.trans (hG.le_iterate_of_growth 2 s)
    have s1 : card 𝒞.θ + card 𝓗.E ^ k ≤ G^[3] s := hG.lev_100 h0 h1
    have s2 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[4] s :=
      hG.lev_100 s1 (hG.up h2 (by norm_num : 2 ≤ 3))
    have mul_vec_eq_zero_of_det_ne_zero : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) ≤ G^[5] s :=
      hG.lev_100 s2 (hG.up h3 (by norm_num : 2 ≤ 4))
    have determinant_product_equations_of_pos : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) + (g - k) * b ≤
        G^[6] s := hG.lev_100 mul_vec_eq_zero_of_det_ne_zero (hG.up h4 (by norm_num : 2 ≤ 5))
    exact hG.up determinant_product_equations_of_pos (by norm_num : 6 ≤ 11)
  have h_loc_17337 := h_mem_505 E (G^[11] s) ((g - k) * (𝒞.k₁ + 1)) ((g - k) * b) (Base 𝒞 E.τ ⊕ Variants_1 𝓗 k) 𝒞.θ (Fin k → 𝓗.E)
    ((Fin g → 𝓗.E) × 𝒞.Φ) w₁ (Λ.point ∘ .inl) Λ.u Λ.target T map_product_le_add_degree_1 h_loc_20486 (funext hme_109) ⟨a₀, h_loc_8050.one⟩ hu wed_100
    (valuation_condition_mono_1 analytic_condition_12 (hG.le_iterate_of_growth 11 s)) F x' (hF.trans (hG.le_iterate_of_growth 11 s)) h_loc_12067
  rcases h_loc_17337 with hex | hineq
  · left
    refine exceptional_mono_1 hex ?_
    rw [h_loc_20796]
    exact hG' 12 (by norm_num)
  right
  have h_loc_13134 : x' ∘ (Λ.point ∘ Sum.inl) = x ∘ Sum.inl := rfl
  have polynomial_growth_of_matrix_bounds : x' ∘ Λ.target = fun q : (Fin g → 𝓗.E) × 𝒞.Φ =>
      (fun E' => aeval x (𝓗.D E')) q.1 * ((fun f' => aeval x (𝒞.W f')) ^ (g - k)) q.2 := by
    funext q
    change aeval X₀ (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval X₀ 1 = _
    rw [map_one, div_one, aeval_rename, map_mul, map_pow]
    rfl
  have h_loc_19477 : aeval X₀ (rename Sum.inl (𝓗.D E₀)) = aeval x (𝓗.D E₀) := by
    rw [aeval_rename]
    rfl
  have h_loc_24253 : ∀ I, x' (Λ.u I) = aeval x (𝓗.D E₀) / aeval X₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) * π I := by
    intro I
    have h_loc_6676 : aeval W₀ (rename Sum.inl (𝓗.D E₀) ^ k * base_relation_polynomial 𝓗 a₀ E₀ col σ ^ (g - k) *
        minor_polynomial 𝓗 a₀ col I - base_relation_polynomial 𝓗 a₀ E₀ col σ * indexed_polynomial_family 𝓗 a₀ E₀ col σ I) = 0 := by
      have spe_100 : aeval W₀ (minor_polynomial 𝓗 a₀ col I) =
          P⁻¹ ^ k * (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det := by
        have h' : aeval W₀ (minor_polynomial 𝓗 a₀ col I) = factorial_smul_alternating_expansion (fun e (q : E.τ × 𝓗.E) =>
            𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 q.1 (w l)) e q.2) col I :=
          aeval_minor_polynomial 𝓗 a₀ col w (fun t l => aev_100 t (w l)) I
        rw [h']
        show (Matrix.of fun i j => 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 (col j).1 (w l)) (I i) (col j).2).det = _
        have hm : (Matrix.of fun i j => 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 (col j).1 (w l)) (I i) (col j).2) =
            P⁻¹ • Matrix.of fun a b => ∑ j, C (I a) j * A j (col b) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          exact h_loc_7251 (I a) (col b)
        rw [hm, det_smul, Fintype.card_fin]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, h_loc_19122, h_loc_7493, spe_100, h_loc_13247, ← local_valuation_transfer_of_variable_family I, sub_eq_zero]
      have h_loc_6280 : P ^ k * P⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
      linear_combination ((selected_minor A col σ).det ^ (g - k) *
        (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det) * h_loc_6280
    have hrel := hspec _ h_loc_6676
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, sub_eq_zero, h_loc_19477] at hrel
    have h_loc_7964 : aeval X₀ (minor_polynomial 𝓗 a₀ col I) = π I := aeval_minor_polynomial 𝓗 a₀ col x v I
    rw [h_loc_7964] at hrel
    have hN' : aeval X₀ (indexed_polynomial_family 𝓗 a₀ E₀ col σ I) = aeval x (𝓗.D E₀) ^ k *
        aeval X₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) ^ (g - k) * π I / aeval X₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) := by
      rw [eq_div_iff h_ne_zero_379, hrel]
      ring
    change aeval X₀ (rename Sum.inl (𝓗.D E₀) * indexed_polynomial_family 𝓗 a₀ E₀ col σ I) /
      aeval X₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = _
    rw [map_mul, map_mul, map_pow, map_pow, h_loc_19477, hN']
    field_simp <;> ring
  have h_le_8668 : logHeight (x' ∘ Λ.u) = logHeight π := by
    have h : x' ∘ Λ.u = (aeval x (𝓗.D E₀) / aeval X₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ)) • π := funext fun I => h_loc_24253 I
    rw [h, logHeight_smul_eq_logHeight _ (div_ne_zero hPx h_ne_zero_379)]
  have h_loc_3903 : logHeight (x' ∘ Λ.target) = logHeight (fun E' => aeval x (𝓗.D E')) +
      ((g - k : ℕ) : ℝ) * logHeight (fun f' => aeval x (𝒞.W f')) := by
    rw [polynomial_growth_of_matrix_bounds, logHeight_fun_mul_eq (x := fun E' => aeval x (𝓗.D E')) (y := (fun f' => aeval x (𝒞.W f')) ^ (g - k))
      (fun h => hPx (congrFun h E₀)) (fun h => pow_ne_zero (g - k) hWx (congrFun h f)), logHeight_pow]
  rw [h_loc_3903, h_le_8668, h_loc_13134] at hineq
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hnum : 0 ≤ logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)| := by
    have := logHeight_nonneg π
    have := logHeight_nonneg (x ∘ Sum.inl)
    linarith
  have height_ratio_le : (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((G^[11] s : ℕ) + 1 : ℝ) ≤
      (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((s : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    have := hG.le_iterate_of_growth 11 s
    exact_mod_cast Nat.add_le_add_right this 1
  have hC : ((G (G^[11] s) : ℕ) : ℝ) ≤ (G' s : ℝ) := by
    rw [h_loc_20796]
    exact_mod_cast hG' 12 (by norm_num)
  have hcast : ((g - k : ℕ) : ℝ) = (g : ℝ) - k := Nat.cast_sub hk
  rw [Nat.cast_mul, hcast] at hineq
  push_cast at hineq
  linarith [hineq, height_ratio_le, hC]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

public theorem cone_polynomial_property : cone_polynomial_condition_2 :=
  cone_polynomial_condition_2.cone_polynomial_condition_of_differentiability cone_polynomial_condition_2.finite_field_matrix_criterion cone_polynomial_condition_2.polynomial_bound_condition_21

end w_arith.AbelianHeights_1.GradedOperatorExpansion
