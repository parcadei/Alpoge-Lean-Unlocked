module
public import P.IntegralPointOfEmptyChart_M12388
public import P.NormalizedCoordinateEqOne_M92646
public import P.ConstSelf_M04878
public import P.ExistsBoundedNonzeroPolynomial_M06378
public import P.AnalyticChartOfFullSubgroup_M11379

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial w_arith.V.EffectiveForm_1

namespace nonarchimedean_valuation_condition

theorem integer_polynomial_valuation_nsmul {Φ : Polynomial ℤ} (h : integer_polynomial_valuation_condition Φ) {c : ℕ} (hc : c ≠ 0) :
    integer_polynomial_valuation_condition (c • Φ) := by
  intro j hj
  obtain ⟨a, b, r, hr, hab⟩ := h j hj
  refine ⟨a, (c : Polynomial ℤ) * b, c * r, mul_ne_zero (by exact_mod_cast hc) hr, ?_⟩
  rw [nsmul_eq_mul, Polynomial.C_mul, ← hab, Polynomial.C_eq_natCast]
  ring

theorem taylor_valuation_estimates_nsmul {Φ : Polynomial ℤ} {e e' c : ℕ} (h : TaylorValuationEstimates e Φ) (he : e ≤ e')
    (hc : c * e ≤ e') :
    TaylorValuationEstimates e' (c • Φ) := by
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans (h.1.trans he), fun i => ?_⟩
  rw [Polynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (h.2 i)).trans hc

end nonarchimedean_valuation_condition

theorem number_field_valuation_estimate_13 : nonarchimedean_valuation_condition := by
  intro h_loc_22470 h_le_2234 h_loc_11661 G G' blo_104 hT hne_107 hTS h_loc_8218 h_loc_19122 h_ne_zero_522 h_loc_13004 S g θ hA Ω _ _ _ _ _ _ P o ξ T Ψ F h_finite_18
      h_le_5286
  classical
  have hG : Num_100 G := blo_104.1
  have hL : Lift G G' := blo_104.lift
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  have hS : S.homogeneous_chart_data g θ := hA.1
  obtain ⟨V₁, hV₁, h_loc_1326⟩ := h_loc_8218 S g θ hA
  obtain ⟨o', b', T', hδ⟩ := Ψ.alg_of_size_sub
  obtain ⟨mul_vec_mem_valuation_ring, e, he, h_ne_zero_407⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous (0 : S.G.FieldValuedPoint S.E)
  obtain ⟨n, f, V₂, hn, hng, hV₂, h_arg_11714, hfe, hf⟩ := h_loc_13004 S g θ hA Ω
      (P - Ψ.Q) o' b' T' Ψ.H hδ Ψ.polynomial_component_1 mul_vec_mem_valuation_ring e he h_ne_zero_407
  set stable_under_block_det := G g + G g with h_arg_2419
  obtain ⟨p, O, hp, hgp, h_loc_3522, h_loc_17970, h_loc_15536, hPl⟩ := h_loc_19122 stable_under_block_det S.k S.E (V₁ ∪ V₂) (hV₁.homogeneous_ideal_linear_specialization hV₂)
  have hlo_168 : S.iterated_derivative_bound O := h_loc_1326 O fun t ht => h_loc_15536 t (Finset.mem_union_left _ ht)
  have h_mem_2409 : ∀ t ∈ V₂, t ∈ O := fun t ht => h_loc_15536 t (Finset.mem_union_right _ ht)
  set g₃ := G stable_under_block_det ^ 2 with h_arg_11185
  have h_le_1127 : g ≤ g₃ := by
    have h1 := hG.weight_lt_of_boundary_bound g
    have h2 := hG.weight_lt_of_boundary_bound stable_under_block_det
    have h3 : G stable_under_block_det ≤ G stable_under_block_det ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have h_le_2685 : p ^ 2 ≤ g₃ := Nat.pow_le_pow_left h_loc_3522 2
  obtain ⟨V₃, hV₃, h_arg_9218⟩ := hTS S g₃ θ (hA.mono h_le_1127)
  set V : Finset S.E := Ψ.V ∪ (V₁ ∪ V₂) ∪ V₃ with h_arg_13208
  set h_loc_19474 := g + stable_under_block_det + G g₃ with h_arg_6313
  have hV : bounded_exceptional_finset h_loc_19474 V := (Ψ.constants.1.homogeneous_ideal_linear_specialization (hV₁.homogeneous_ideal_linear_specialization hV₂)).homogeneous_ideal_linear_specialization hV₃
  obtain ⟨h_arg_12745, h_le_6842⟩ := nonarchimedean_valuation_condition.finite_dimensional_adjoin_and_rank_bound (k := S.k) hV
  have := h_finite_18
  let F₁ : IntermediateField S.k S.E := F ⊔ IntermediateField.adjoin S.k (V : Set S.E)
  obtain ⟨h_arg_8678, h_arg_6456⟩ := nonarchimedean_valuation_condition.finite_dimensional_sup_and_finrank_bound F (IntermediateField.adjoin S.k
      (V : Set S.E))
  obtain ⟨⟨σ, h_arg_320, q, rat_norm_inv_two_le_one, hqp, h_loc_2950⟩, h_loc_18314⟩ := hPl F₁ h_arg_8678
  set d := finrank ℚ S.k * finrank S.k F₁ with h_arg_3825
  obtain ⟨Φ₀, h_arg_14204, h_arg_13744, h_mem_2415⟩ := hne_107 S (g + p ^ d) θ (hA.mono
      (Nat.le_add_right _ _)) O hlo_168 q σ rat_norm_inv_two_le_one
    (hqp.trans (Nat.le_add_left _ _)) h_loc_2950
  have h_le_6310 : F₁.fixingSubgroup ≤ F.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le le_sup_left
  have h_mem_1680 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ V, τ t = t := by
    intro τ hτ t ht
    have h := (mem_fixingSubgroup_iff _).1 hτ t
      ((le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
        (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 ht)))
    rwa [AlgEquiv.smul_def] at h
  have h_mem_892 : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ Ψ.V, τ t = t := fun τ hτ t ht =>
    h_mem_1680 τ hτ t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have hp2 : ∀ τ ∈ F₁.fixingSubgroup, ∀ u : S.G.FieldValuedPoint S.E, p ^ 2 • u = 0 → S.arithmeticAction_1 τ u = u := by
    intro τ hτ u hu
    refine intermediate_polynomial_reduction.arithmetic_action_eq_of_fixing S F₁ (fun y c hy hc l => ?_) hτ
    exact (le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
      (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (h_arg_9218 (p ^ 2) u y c (pow_ne_zero 2 hp.ne_zero) h_le_2685 hu hy hc l))))
  set A : Set (S.G.FieldValuedPoint S.E) := {z | ∃ w, z.BaseChangeCompatibility w ∧ projective_valuation_matrix_condition (G' g) ξ T w ∧
    ∃ m : ℕ, m ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, S.arithmeticAction_1 τ (m • z) = m • z} with h_arg_14139
  have h_mem_2294 : ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ Ψ.V, τ t = t) → ∀ z ∈ A, S.arithmeticAction_1 τ z ∈ A := by
    rintro τ hτ h_arg_9225 z ⟨w, hw, hgen, m, hm, h_le_8158⟩
    obtain ⟨h1, h2⟩ := nonarchimedean_valuation_condition.point_coordinate_condition_aut S Ψ.sized (fun x =>
        (Ψ.polynomial_condition_of_descent τ h_arg_9225 x).1) hw hgen
    refine ⟨_, h1, h2, m, hm, fun τ' hτ' => ?_⟩
    rw [← map_nsmul, h_le_8158 τ hτ]
    exact h_le_8158 τ' hτ'
  have h_mem_2009 : ∀ τ ∈ F.fixingSubgroup, ∀ z ∈ A, IsOfFinAddOrder (S.arithmeticAction_1 τ z - z) := by
    rintro τ hτ z ⟨-, -, -, m, hm, h_le_8158⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero hm, by
      rw [smul_sub, ← map_nsmul, h_le_8158 τ hτ, sub_self]⟩
  have h_loc_9611 : G^[6] (G g₃) ≤ G' g := by
    have h1 : stable_under_block_det ≤ G^[2] g := hG.lev_100 (i := 1) le_rfl le_rfl
    have h2 : G g₃ ≤ G^[5] g := hG.apply_le_iterate_succ (hG.pow_le_span_bounded_monomials (i := 3) (hG.apply_le_iterate_succ h1)
      ((hG.thousand_le_majorant g).trans' (by norm_num) |>.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl)))
    exact hL.le (hG.iterate_le_iterate_add_1 6 h2) (by norm_num)
  have hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.FieldValuedPoint S.E, p • u = 0 → x' - x - u ∈ Ψ.H → u ∈ Ψ.H := by
    rintro x ⟨w, hw, hgen, -⟩ x' ⟨w', hw', h_loc_18392, -⟩ u hpu hxu
    have h_loc_16770 := nonarchimedean_valuation_condition.homogeneous_point_relation_1 S Ψ.sized hw' h_loc_18392
    have hloc : x + u ∈ S.binary_witt_polynomials P := by
      have h := (S.mem_point_subgroup_iff P _).1 (Ψ.le (neg_mem hxu)) x' h_loc_16770
      convert h using 1
      abel
    obtain ⟨map_polynomial_family_comp, -, h_ne_zero_1195⟩ := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep u).interior_of_base_change
    have hc := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep u).smul (inv_ne_zero h_ne_zero_1195)
    have hcb : ((u.1.rep map_polynomial_family_comp)⁻¹ • u.1.rep) map_polynomial_family_comp = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h_ne_zero_1195]
    have hpg : p ≤ g₃ := (Nat.le_self_pow two_ne_zero p).trans h_le_2685
    have h_mem_256 := h_arg_9218 p u _ map_polynomial_family_comp hp.ne_zero hpg hpu hc hcb
    have hstab := nonarchimedean_valuation_condition.homogeneous_valuation_growth_bound S hG hT h_ne_zero_522 hS
      (h_le_1127.trans (hG.weight_lt_of_boundary_bound g₃).le) Ψ.sized hw (hgen.mono h_loc_9611) hc (fun l => hV₃.2 _ (h_mem_256 l)) hloc
    obtain ⟨form_nonneg_of_mem, h_arg_4619, h_arg_9818⟩ := Ψ.index
    have hcop : Nat.Coprime p Ψ.n := by
      have := hG.weight_lt_of_boundary_bound g
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt form_nonneg_of_mem (by omega))
    obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have key : u = a • (p • u) + c • (Ψ.n • u) := by
      conv_lhs => rw [← one_smul ℤ u, ← hac]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [key, hpu, smul_zero, zero_add]
    exact Ψ.H.zsmul_mem (h_arg_9818 u hstab) c
  set I : Set (S.E ≃ₐ[S.k] S.E) := {τ | τ ∈ F₁.fixingSubgroup ∧ ramification_condition O 1 τ} with h_arg_6165
  have combine_arithmetic_bounds : ∀ τ ∈ I, ∀ z ∈ A, S.arithmeticAction_1 τ z - z ∈ Ψ.H := by
    rintro τ ⟨h_arg_8766, h_loc_25075⟩
    exact nonarchimedean_valuation_condition.residue_characteristic_subgroup_bound S h_loc_22470 h_le_2234 h_loc_11661 hΛ hlo_168 hp h_loc_17970
        Ψ.exists_pow_eq_point h_loc_25075
      (fun b => (Ψ.polynomial_condition_of_descent τ (h_mem_892 τ h_arg_8766) b).2) (hp2 τ h_arg_8766) (h_mem_2294 τ (h_le_6310 h_arg_8766) (h_mem_892 τ h_arg_8766))
      (h_mem_2009 τ (h_le_6310 h_arg_8766)) hsep
  have h_loc_4613 : {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I,
      τ a = a) ∧ O.valuation a = γ} =
      {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F₁.fixingSubgroup,
          ramification_condition O 1 τ → τ a = a) ∧
        O.valuation a = γ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ h_loc_25075 => ha τ ⟨hτ, h_loc_25075⟩, h3⟩
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ => ha τ hτ.1 hτ.2, h3⟩
  have h_loc_20058 : valuation_inertia_condition O p I := by
    unfold valuation_inertia_condition
    rw [h_loc_4613]
    exact Set.finite_of_encard_le_coe h_loc_18314
  have h_le_1590 : h_loc_20058.toFinset.card ≤ d + 1 :=
    nonarchimedean_valuation_condition.to_finset_card_le_of_encard_le h_loc_20058 (by rw [h_loc_4613]; exact h_loc_18314)
  have h_mem_1483 : ∀ l, e l ∈ O := fun l => h_mem_2409 _ (h_arg_11714 l).1
  let C : cone_polynomial_condition_2.AnalyticLocalSection S O :=
    { o := mul_vec_mem_valuation_ring, e, reindex_auxiliary_polynomial := he, zero_base_change := h_ne_zero_407, integral := h_mem_1483, add :=
        (h_le_2234 S O hlo_168).1 mul_vec_mem_valuation_ring e he h_ne_zero_407 h_mem_1483 }
  let R : cone_polynomial_condition_2.AnalyticSubgroupChart S O :=
    ⟨C, n, f, Ψ.H, ⊤, hn, hfe, fun l α => h_mem_2409 _ ((h_arg_11714 l).2 α), le_top, fun p' _ => hf p'⟩
  have hnp : n < p := by have := hG.weight_lt_of_boundary_bound g; omega
  have hunit : O.valuation (R.n : S.E) = 1 :=
    intermediate_polynomial_reduction.valuation_prime_and_j_constant_eq_one O hp h_loc_17970 (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hn) hnp)
  have hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    rintro τ ⟨hτ, -⟩
    have h_mem_2140 : ∀ t ∈ V₂, t ∈ V := fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ ht))
    exact ⟨fun l m => h_mem_1680 τ hτ _ (h_mem_2140 _ ((h_arg_11714 l).2 m)), fun l => h_mem_1680 τ hτ _ (h_mem_2140 _
        (h_arg_11714 l).1)⟩
  have h_le_4010 : finrank S.k F₁ ≤ g * h_loc_19474 ^ h_loc_19474 := h_arg_6456.trans (Nat.mul_le_mul h_le_5286 h_le_6842)
  have h_le_4336 : d ≤ g * (g * h_loc_19474 ^ h_loc_19474) :=
    Nat.mul_le_mul (nonarchimedean_valuation_condition.finrank_le_genus_of_chart hS) h_le_4010
  have evr_100 : stable_under_block_det ≤ G^[2] g := hG.lev_100 (i := 1) le_rfl le_rfl
  have blm_100 : G stable_under_block_det ≤ G^[3] g := hG.apply_le_iterate_succ evr_100
  have def_100 : g₃ ≤ G^[4] g := hG.pow_le_span_bounded_monomials (i := 3) blm_100
    ((hG.thousand_le_majorant g).trans' (by norm_num) |>.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
  have par_102 : G g₃ ≤ G^[5] g := hG.apply_le_iterate_succ def_100
  have auxiliary_height_bound : g + stable_under_block_det ≤ G^[5] g := hG.up (hG.lev_100 (i := 2) (hG.le_iterate_of_growth 2 g) evr_100) (by norm_num)
  have polynomial_matrix_data_1 : h_loc_19474 ≤ G^[6] g := hG.lev_100 auxiliary_height_bound par_102
  have ideal_polynomial_data : h_loc_19474 ^ h_loc_19474 ≤ G^[7] g := hG.pow_le_span_bounded_monomials polynomial_matrix_data_1 polynomial_matrix_data_1
  have hlo_149 : g * h_loc_19474 ^ h_loc_19474 ≤ G^[8] g := hG.mat_101 (hG.up (hG.le_iterate_of_growth 7 g) le_rfl) ideal_polynomial_data
  have assemble_block_matrix : d ≤ G^[9] g := h_le_4336.trans (hG.mat_101 (hG.le_iterate_of_growth 8 g) hlo_149)
  have h_loc_24637 : p ^ d ≤ G^[10] g := hG.pow_le_span_bounded_monomials (hG.up (h_loc_3522.trans blm_100) (by norm_num)) assemble_block_matrix
  have residue_bound : G (g + p ^ d) ≤ G^[12] g := hG.apply_le_iterate_succ (hG.lev_100 (hG.le_iterate_of_growth 10 g) h_loc_24637)
  have ad_mul_vec_eq_zero_2 : p ^ h_loc_20058.toFinset.card ≤ G^[11] g := by
    have h1 : 1 ≤ G^[9] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 9 g; omega
    exact (Nat.pow_le_pow_right hp.pos h_le_1590).trans
      (hG.pow_le_span_bounded_monomials (i := 10) (hG.up (h_loc_3522.trans blm_100) (by norm_num)) (hG.lev_100 assemble_block_matrix h1))
  have index_matrix : n * p ^ h_loc_20058.toFinset.card ≤ G^[12] g :=
    hG.mat_101 (hG.up (show n ≤ G^[1] g from hng) (by norm_num)) (hG.up ad_mul_vec_eq_zero_2 (by norm_num))
  refine ⟨V, σ, (R.n * p ^ h_loc_20058.toFinset.card) • Φ₀, hV.mono (hL.le polynomial_matrix_data_1 (by norm_num)),
    fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht), h_le_6310 h_arg_320, h_mem_1680 σ h_arg_320, ?_,
        ?_, ?_⟩
  · exact nonarchimedean_valuation_condition.integer_polynomial_valuation_nsmul h_arg_14204 (mul_ne_zero hn
      (pow_ne_zero _ hp.ne_zero))
  · exact nonarchimedean_valuation_condition.taylor_valuation_estimates_nsmul h_arg_13744 (hL.le residue_bound (by norm_num)) (hL.le
      (hG.mat_101 index_matrix residue_bound) (by norm_num))
  · intro x w m hxw hgen hm hfix τ h_mem_715 h_arg_9225
    have hx : x ∈ A := ⟨w, hxw, hgen, m, hm, hfix⟩
    have h_mem_2066 : ∀ t ∈ Ψ.V, τ t = t := fun t ht => h_arg_9225 t (Finset.mem_union_left _
        (Finset.mem_union_left _ ht))
    exact nonarchimedean_valuation_condition.analytic_chart_of_full_subgroup S h_loc_22470 h_le_2234 hlo_168 hp h_loc_17970 R rfl hunit I hI h_loc_20058 σ Φ₀
        h_mem_2415
      (h_mem_2294 σ (h_le_6310 h_arg_320) (h_mem_892 σ h_arg_320)) combine_arithmetic_bounds hx (h_mem_2294 τ h_mem_715 h_mem_2066 x hx) (h_mem_2009 τ h_mem_715 x hx)

end Corollaries_1.LogCotangent_1
