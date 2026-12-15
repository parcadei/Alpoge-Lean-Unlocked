import Mathlib
import P.ExistsNonzeroMinorAndLargerVanish_M83831
import P.ValuativeRankOneBounds_M62595
import P.ArithmeticAction_M22590
import P.FiniteTypeOfOpenFiberPoint_M90807
import P.DerivEqSubBaseValue_M40863
import P.DetDenNeZero_M11879
import P.EllipticFunctionFieldProperty_M03001
import P.ExistsIntegralCommutatorExpansion_M78230

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses

open EllipticFunctionArithmetic (complex_polynomial_relation IsCM_1 complex_zero_locus_of_ideal)
open Classical

theorem reconstruction_induction_step {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B) (h_loc_19122 : analytic_extension_condition_80)
    (h_arg_10247 : AnalyticFieldExtensions_1.analytic_polynomial_condition_local) (hK2 : projective_image_homogenization_principle) (h_loc_1336 : prime_level_subgroup_1) (polynomial_extension : intermediate_field_analyticity_2) (n : ℕ) (ih : ∀ n' < n, PolynomialValueReconstruction n') :
    analytic_field_condition_at n := by
  intro K0 hK0 x r h_loc_9143 halg
  by_cases hrn : r < n
  · obtain ⟨x', T, FilteredCoefficientConditions, a, IndependentResidueFamily, -, h_le_7116, hrk, hT, h_le_3485, exi_115⟩ :=
      hK2 A B hA hU h_loc_19122 n K0 hK0 x r hrn h_loc_9143 halg
    rw [← hrk]
    refine polynomial_extension h_arg_10247 n ih K0 hK0 x' r h_le_7116 T FilteredCoefficientConditions a IndependentResidueFamily hT h_le_3485 ?_
    filter_upwards [exi_115] with m hm
    obtain ⟨h_loc_20222, g, z, h_exists_154, h_loc_8439⟩ := hm
    exact ⟨h_loc_20222, g, z, h_exists_154, h_loc_8439, h_loc_1336 h_arg_10247 n K0 hK0 T FilteredCoefficientConditions a (complexify_polynomials IndependentResidueFamily) g z (x' m) h_loc_20222 h_exists_154 h_loc_8439⟩
  · have h1 : (n : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast (not_lt.mp hrn)
    exact le_trans h1 le_self_add

theorem reconstruction_of_analytic_extension {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B) (h_loc_19122 : analytic_extension_condition_80)
    (h_arg_10247 : AnalyticFieldExtensions_1.analytic_polynomial_condition_local) (hK1 : coordinate_field) (hK2 : projective_image_homogenization_principle) (h_loc_1336 : prime_level_subgroup_1) (polynomial_extension : intermediate_field_analyticity_2) : ∀ n, PolynomialValueReconstruction n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact hK1 n (reconstruction_induction_step hA hU h_loc_19122 h_arg_10247 hK2 h_loc_1336 polynomial_extension n ih)

theorem analytic_extension_property : analytic_extension_condition_75 := by
  intro h_arg_10247 hK1 hK2 h_loc_1336 polynomial_extension A B hA hU h_loc_19122 n
  exact reconstruction_of_analytic_extension hA hU h_loc_19122 h_arg_10247 hK1 hK2 h_loc_1336 polynomial_extension n

theorem complex_polynomial_relation_refl (z : ℂ) : complex_polynomial_relation 1 z z := by
  obtain ⟨τ, hτ⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation z
  exact ⟨τ, τ, by simp, hτ.symm, hτ.symm⟩

theorem analytic_extension_of_complex_set {n : ℕ} (Y : Set (Fin n → ℂ)) : AnalyticFieldExtensions_1.complex_dimension_condition Y n :=
  ⟨Finset.univ, by simp, fun i =>
    Or.inr ⟨i, Finset.mem_univ i, 1, fun x _ => complex_polynomial_relation_refl (x i)⟩⟩

theorem ideal_complexity_le_num_vars {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : AnalyticFieldExtensions_1.polynomial_ideal_complexity q ≤ n := by
  unfold AnalyticFieldExtensions_1.polynomial_ideal_complexity
  have h1 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) ≤
      Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ q) Ideal.Quotient.mk_surjective
  have h2 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  rw [h2] at h1
  have h3 := Cardinal.toNat_le_toNat h1 Cardinal.natCast_lt_aleph0
  simpa using h3

theorem exists_integer_with_log_defect_bound {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) :
    -(n : ℤ) ≤ AnalyticFieldExtensions_1.local_derivation_defect q ∧ AnalyticFieldExtensions_1.local_derivation_defect q ≤ n := by
  unfold AnalyticFieldExtensions_1.local_derivation_defect
  have h1 : sInf {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal q) r} ≤ n := Nat.sInf_le (analytic_extension_of_complex_set _)
  have h2 := ideal_complexity_le_num_vars q
  generalize sInf {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal q) r} = s at h1 ⊢
  generalize AnalyticFieldExtensions_1.polynomial_ideal_complexity q = d at h2 ⊢
  constructor <;> omega

theorem matrix_index_list_spec : AnalyticFieldExtensions_1.Z.matrix_index_list_1 := by
  intro int_109 n p hp
  choose Qs hQs hcov using fun e : ℤ => int_109 n p hp e
  refine Set.Finite.subset ((Finset.Icc (-(n : ℤ) + 1) (n + 1)).finite_toSet.biUnion
    fun e _ => (Qs e).finite_toSet) ?_
  rintro q ⟨hq, hpq, h_loc_20420⟩
  have hb := exists_integer_with_log_defect_bound q
  obtain ⟨q', h_loc_20828, h_loc_10235⟩ := hcov (AnalyticFieldExtensions_1.local_derivation_defect q + 1) q hq hpq (by omega)
  have h_loc_23818 : q' = q := by
    by_contra eva_108
    have hlt : q' < q := lt_of_le_of_ne h_loc_10235 eva_108
    have h1 := h_loc_20420 q' (hQs _ q' h_loc_20828).1 (hQs _ q' h_loc_20828).2.1 hlt
    have h2 := (hQs _ q' h_loc_20828).2.2
    omega
  rw [h_loc_23818] at h_loc_20828
  exact Set.mem_biUnion (x := AnalyticFieldExtensions_1.local_derivation_defect q + 1)
    (by rw [Finset.coe_Icc, Set.mem_Icc]; constructor <;> omega) (Finset.mem_coe.mpr h_loc_20828)


theorem polynomial_relation_trans {N M : ℕ} {x y w : ℂ} (h1 : complex_polynomial_relation N x y) (h2 : complex_polynomial_relation M y w) :
    ∃ K : ℕ, complex_polynomial_relation K x w :=
  EllipticFunctionArithmetic.J.polynomial_root_condition_holds_1 N M x y w h1 h2

theorem is_cm_of_polynomial_relation {N : ℕ} {x y : ℂ} (h : complex_polynomial_relation N x y) (hx : IsCM_1 x) : IsCM_1 y :=
  (EllipticFunctionArithmetic.J.polynomial_matrix_result N x y h).1 hx

theorem is_cm_of_diagonal_relation {N : ℕ} {x : ℂ} (hN : 2 ≤ N) (h : complex_polynomial_relation N x x) : IsCM_1 x :=
  (EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence x).2 ⟨N, hN, h⟩

theorem cm_mem_algebraic_closure {x : ℂ} (hx : IsCM_1 x) : x ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨N, hN, h⟩ := (EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence x).1 hx
  exact EllipticFunctionArithmetic.C.elliptic_function_field_property N hN x h

theorem countable_adjoin (s : Finset ℂ) :
    Countable (IntermediateField.adjoin ℚ (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le (F := ℚ) (s : Set ℂ)).trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

theorem fg_adjoin_finset_2 (s : Finset ℂ) : (IntermediateField.adjoin ℚ (s : Set ℂ)).FG := ⟨s, rfl⟩

theorem exists_finite_relation_generators {n : ℕ} (x : Fin n → ℂ) (r : ℕ) :
    complex_tuple_rank_condition x r ↔ ∃ T : Finset (Fin n), T.card ≤ r ∧
      ∀ i, IsCM_1 (x i) ∨ ∃ a ∈ T, ∃ N : ℕ, complex_polynomial_relation N (x a) (x i) := by
  unfold complex_tuple_rank_condition AnalyticFieldExtensions_1.complex_dimension_condition
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with ⟨c, hc, hcx⟩ | ⟨a, ha, N, hN⟩
    · left
      rw [hcx x (Set.mem_singleton x)]
      exact hc
    · exact Or.inr ⟨a, ha, N, hN x (Set.mem_singleton x)⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with hc | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨x i, hc, fun y hy => by rw [Set.mem_singleton_iff.mp hy]⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hN⟩

theorem bounded_correspondence_on_zero_locus {n : ℕ} (h_arg_11055 : analytic_field_extension_principle) (h_arg_1710 : analytic_descent_1) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p.IsPrime) (T' : Finset (Fin n)) (hT' : coordinate_independence_mod_ideal p T') :
    ∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ complex_zero_locus_of_ideal p, EllipticFunctionArithmetic.Bou_100 N y i k := by
  intro i hi k hk N szp_100
  obtain ⟨x, hxV, -, hxg⟩ := h_arg_11055 n p hp _ (countable_adjoin ∅)
  have commuting_matrix_polynomial_relation := (h_arg_1710 n p hp x hxV hxg).2
  have hrel := szp_100 x hxV
  have hle : complex_tuple_rank_condition x (T'.card - 1) := by
    rw [exists_finite_relation_generators]
    by_cases hik : i = k
    · rw [← hik] at hrel
      have commute_adjoin_of_commute_pow : IsCM_1 (x i) := is_cm_of_diagonal_relation (hrel.2 rfl) hrel.1
      refine ⟨T'.erase i, by rw [Finset.card_erase_of_mem hi], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hai : a = i
        · rw [hai] at haM
          exact Or.inl (is_cm_of_polynomial_relation (haM x hxV) commute_adjoin_of_commute_pow)
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hai, ha⟩, M, haM x hxV⟩
    · refine ⟨T'.erase k, by rw [Finset.card_erase_of_mem hk], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hak : a = k
        · rw [hak] at haM
          obtain ⟨K, hK⟩ := polynomial_relation_trans hrel.1 (haM x hxV)
          exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩, K, hK⟩
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hak, ha⟩, M, haM x hxV⟩
  have h1 : AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal p) (T'.card - 1) := (commuting_matrix_polynomial_relation _).mpr hle
  have h2 := Nat.sInf_le (show T'.card - 1 ∈ {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal p) r} from h1)
  rw [← hT'.2] at h2
  have h3 : 0 < T'.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

noncomputable def exists_bounded_stabilizer_lift {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) : Fin T'.card → ℂ :=
  fun a => u (T'.equivFin.symm a)

theorem reindexed_lift_apply {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) (ht : t ∈ T') :
    exists_bounded_stabilizer_lift T' u (T'.equivFin ⟨t, ht⟩) = u t := by
  simp [exists_bounded_stabilizer_lift]

noncomputable def sized_presentation_of_normalizer_reduction {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    Finset (Fin T'.card) :=
  if h : t ∈ T' then {T'.equivFin ⟨t, h⟩}
  else if h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, complex_polynomial_relation M (u b) (u t) then
    {T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩}
  else ∅

theorem card_coordinate_choice_le_one {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    (sized_presentation_of_normalizer_reduction T' u t).card ≤ 1 := by
  unfold sized_presentation_of_normalizer_reduction
  split_ifs <;> simp

theorem lift_preserves_coordinate_condition {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : coordinate_set_condition_1 (complex_zero_locus_of_ideal p) T') {u : Fin n → ℂ} (hu : u ∈ complex_zero_locus_of_ideal p) {r : ℕ} (hr : complex_tuple_rank_condition u r) :
    complex_tuple_rank_condition (exists_bounded_stabilizer_lift T' u) r := by
  rw [exists_finite_relation_generators] at hr ⊢
  obtain ⟨IsTerm, hTm, commuting_matrix_polynomial_relation⟩ := hr
  refine ⟨IsTerm.biUnion (sized_presentation_of_normalizer_reduction T' u), ?_, fun j => ?_⟩
  · refine le_trans Finset.card_biUnion_le (le_trans ?_ hTm)
    calc ∑ t ∈ IsTerm, (sized_presentation_of_normalizer_reduction T' u t).card ≤ ∑ _t ∈ IsTerm, 1 :=
          Finset.sum_le_sum fun t _ => card_coordinate_choice_le_one T' u t
      _ = IsTerm.card := by simp
  · rcases commuting_matrix_polynomial_relation (T'.equivFin.symm j) with commute_adjoin_of_commute_pow | ⟨t, ht, N, hN⟩
    · exact Or.inl commute_adjoin_of_commute_pow
    · by_cases htT : t ∈ T'
      · refine Or.inr ⟨T'.equivFin ⟨t, htT⟩, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, N, ?_⟩
        · unfold sized_presentation_of_normalizer_reduction
          rw [dif_pos htT]
          exact Finset.mem_singleton_self _
        · rw [reindexed_lift_apply]
          exact hN
      · by_cases h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, complex_polynomial_relation M (u b) (u t)
        · obtain ⟨K, hK⟩ := polynomial_relation_trans h2.choose_spec.2.choose_spec hN
          refine Or.inr ⟨T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩,
            Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, K, ?_⟩
          · unfold sized_presentation_of_normalizer_reduction
            rw [dif_neg htT, dif_pos h2]
            exact Finset.mem_singleton_self _
          · rw [reindexed_lift_apply]
            exact hK
        · rcases hT t with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
          · rw [hcx u hu] at hN
            exact Or.inl (is_cm_of_polynomial_relation hN hc)
          · exact absurd ⟨a, ha, M, haM u hu⟩ h2

theorem is_algebraic_paired_locus {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ]
    (S1 : IntermediateField K1 ℂ) (paired_coordinate_locus_1 : IntermediateField K2 ℂ) (h : ∀ z ∈ S1, z ∈ paired_coordinate_locus_1) {y : ℂ}
    (hy : IsAlgebraic S1 y) : IsAlgebraic paired_coordinate_locus_1 y := by
  let i : S1 →+* paired_coordinate_locus_1 :=
    { toFun := fun a => ⟨a.1, h a.1 a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  obtain ⟨P, hP, h_loc_15097⟩ := hy
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at h_loc_15097
  have hc : (algebraMap paired_coordinate_locus_1 ℂ).comp i = algebraMap S1 ℂ := RingHom.ext fun _ => rfl
  rw [hc]
  exact h_loc_15097

theorem is_algebraic_of_zero_locus {n : ℕ} (matrix_submodule_eq : prime_local_pairing_lower_bounds) {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : coordinate_set_condition_1 (complex_zero_locus_of_ideal p) T') {u : Fin n → ℂ} (hu : u ∈ complex_zero_locus_of_ideal p) (K0 : IntermediateField ℚ ℂ) :
    ∀ z ∈ Set.range u, IsAlgebraic (IntermediateField.adjoin K0 (Set.range (exists_bounded_stabilizer_lift T' u))) z := by
  set E := IntermediateField.adjoin K0 (Set.range (exists_bounded_stabilizer_lift T' u)) with hE
  let NaturalMatrixEmbedding : IntermediateField E ℂ := algebraicClosure E ℂ
  have h_loc_12020 : ∀ z ∈ E, z ∈ NaturalMatrixEmbedding := fun z hz => by
    have h1 : IsAlgebraic E (algebraMap E ℂ ⟨z, hz⟩) := isAlgebraic_algebraMap _
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr h1
  have hqb : ∀ z ∈ algebraicClosure ℚ ℂ, z ∈ NaturalMatrixEmbedding := fun z hz => by
    have h1 : IsAlgebraic ℚ z := (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp hz
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr (h1.tower_top E)
  have h_loc_3752 : ∀ y : ℂ, IsAlgebraic NaturalMatrixEmbedding y → IsAlgebraic E y := fun y hy => hy.restrictScalars (R := E)
  let h_loc_21096 : IntermediateField EllipticFunctionArithmetic.Alg_100 ℂ :=
    { carrier := (NaturalMatrixEmbedding : Set ℂ)
      mul_mem' := fun ha hb => NaturalMatrixEmbedding.mul_mem ha hb
      one_mem' := NaturalMatrixEmbedding.one_mem
      add_mem' := fun ha hb => NaturalMatrixEmbedding.add_mem ha hb
      zero_mem' := NaturalMatrixEmbedding.zero_mem
      algebraMap_mem' := fun z => hqb z z.2
      inv_mem' := fun x hx => NaturalMatrixEmbedding.inv_mem hx }
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ T'
  · have h1 : u j ∈ E := by
      apply IntermediateField.subset_adjoin
      exact ⟨T'.equivFin ⟨j, hj⟩, reindexed_lift_apply T' u j hj⟩
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (h_loc_12020 _ h1)
  · rcases hT j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
    · rw [← hcx u hu] at hc
      exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hqb _ (cm_mem_algebraic_closure hc))
    · have h1 := matrix_submodule_eq M (u a) (u j) (haM u hu)
      have hua : u a ∈ NaturalMatrixEmbedding := h_loc_12020 _ (IntermediateField.subset_adjoin _ _
        ⟨T'.equivFin ⟨a, ha⟩, reindexed_lift_apply T' u a ha⟩)
      have hle : IntermediateField.adjoin EllipticFunctionArithmetic.Alg_100 {u a} ≤ h_loc_21096 :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hua)
      exact h_loc_3752 _ (is_algebraic_paired_locus _ NaturalMatrixEmbedding (fun z hz => hle hz) h1)

theorem lift_zero_locus_field_condition {n : ℕ} (h_arg_2683 : AnalyticFieldExtensions_1.S.exists_valuation_exponent_multiple) (matrix_submodule_eq : prime_local_pairing_lower_bounds) {p : Ideal (MvPolynomial (Fin n) ℂ)}
    {T' : Finset (Fin n)} (hT : coordinate_set_condition_1 (complex_zero_locus_of_ideal p) T') {u : Fin n → ℂ} (hu : u ∈ complex_zero_locus_of_ideal p)
    (K0 : IntermediateField ℚ ℂ) :
    AnalyticFieldExtensions_1.exi_111 K0 (Set.range u) ≤ AnalyticFieldExtensions_1.exi_111 K0 (Set.range (exists_bounded_stabilizer_lift T' u)) := by
  have h := h_arg_2683 K0 ℂ (Set.range u) (Set.range (exists_bounded_stabilizer_lift T' u)) (is_algebraic_of_zero_locus matrix_submodule_eq hT hu K0)
  rw [← h]
  exact Matroid.eRk_mono _ Set.subset_union_left

theorem directional_polynomial_evaluation {K0 : Type} [Field K0] [Algebra K0 ℂ] [Algebra K0 (DirectionalValuationData ℂ)]
    (h0 : ∀ a : K0, algebraMap K0 (DirectionalValuationData ℂ) a =
      (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ a) : DirectionalValuationData ℂ))
    {σ : Type} (v : σ → ℕ → ℂ) (F : MvPolynomial σ K0) :
    MvPolynomial.aeval (fun a => (Filter.Germ.ofFun (v a) : DirectionalValuationData ℂ)) F =
      (Filter.Germ.ofFun (fun m => MvPolynomial.aeval (fun a => v a m) F) : DirectionalValuationData ℂ) := by
  induction F using MvPolynomial.induction_on
  next a =>
    simp only [MvPolynomial.aeval_C, h0]
  next f g hf hg =>
    simp only [map_add, hf, hg]
    rfl
  next f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, hf]
    rfl

theorem erank_le_of_dependent {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type} (v : ι → L)
    (d : ℕ) (h_linIndep_45 : ∀ S : Finset ι, S.card = d + 1 → ¬ AlgebraicIndependent K (fun a : S => v a)) :
    (AlgebraicIndependent.matroid K L).eRk (Set.range v) ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis' (Set.range v)
  have hIc := hI.encard_eq_eRk
  have hk : ((d + 1 : ℕ) : ℕ∞) ≤ I.encard := by
    rw [hIc]
    push_cast
    exact Order.add_one_le_of_lt hlt
  obtain ⟨J, hJI, h_mem_999⟩ := Set.exists_subset_encard_eq hk
  have h_loc_11055 : AlgebraicIndependent K (fun z : J => (z : L)) := hI.indep.subset hJI
  have h_lt_451 : J ⊆ Set.range v := hJI.trans hI.subset
  have h_finite_80 : J.Finite := Set.finite_of_encard_eq_coe h_mem_999
  have h_loc_4412 : J.Nonempty := Set.nonempty_of_encard_ne_zero (by rw [h_mem_999]; simp)
  obtain ⟨z0, h_loc_8439⟩ := h_loc_4412
  obtain ⟨i0, -⟩ := h_lt_451 h_loc_8439
  have : Nonempty ι := ⟨i0⟩
  have hg : ∀ z ∈ J, v (Function.invFun v z) = z := fun z hz => Function.invFun_eq (h_lt_451 hz)
  let S : Finset ι := h_finite_80.toFinset.image (Function.invFun v)
  have hinj : Set.InjOn (Function.invFun v) J := fun z hz z' hz' h => by
    rw [← hg z hz, ← hg z' hz', h]
  have hS : S.card = d + 1 := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj)]
    have h1 := h_finite_80.encard_eq_coe_toFinset_card
    rw [h_mem_999] at h1
    exact_mod_cast h1.symm
  apply h_linIndep_45 S hS
  have hS' : ∀ a ∈ S, v a ∈ J ∧ Function.invFun v (v a) = a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hzJ : z ∈ J := (Set.Finite.mem_toFinset h_finite_80).mp hz
    rw [hg z hzJ]
    exact ⟨hzJ, rfl⟩
  let φ : S → J := fun a => ⟨v a, (hS' a.1 a.2).1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h1 : v a = v b := congrArg Subtype.val h
    apply Subtype.ext
    change a = b
    rw [← (hS' a ha).2, ← (hS' b hb).2, h1]
  exact h_loc_11055.comp φ hφ

theorem trdeg_bound_of_common_relations {K0 : IntermediateField ℚ ℂ} {m : ℕ} (x : ℕ → Fin m → ℂ) (d : ℕ)
    (h_linIndep_45 : ∀ S : Finset (Fin m), S.card = d + 1 → ∃ F : MvPolynomial S K0, F ≠ 0 ∧
      ∀ k, MvPolynomial.aeval (fun a : S => x k a) F = 0) :
    directional_dimension K0 (Set.range (coordinate_sequences x)) ≤ d := by
  letI : Algebra K0 (DirectionalValuationData ℂ) := (complex_constant_hom.comp (algebraMap K0 ℂ)).toAlgebra
  refine erank_le_of_dependent (K := K0) (coordinate_sequences x) d ?_
  intro S hS hind
  obtain ⟨F, hF, h_loc_4150⟩ := h_linIndep_45 S hS
  apply hF
  refine (algebraicIndependent_iff.mp hind) F ?_
  have h1 := directional_polynomial_evaluation (K0 := K0) (fun _ => rfl) (fun (a : S) (k : ℕ) => x k a) F
  have h2 : (fun a : S => coordinate_sequences x a) =
      (fun a : S => (Filter.Germ.ofFun (fun k => x k a) : DirectionalValuationData ℂ)) := rfl
  rw [h2, h1]
  simp only [h_loc_4150]
  rfl

theorem exists_nonzero_rename_mem_prime {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (e : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = AnalyticFieldExtensions_1.polynomial_ideal_complexity p + 1) :
    ∃ G : MvPolynomial S ℂ, G ≠ 0 ∧ MvPolynomial.rename (fun a : S => e a) G ∈ p := by
  by_contra hcon
  have h_le_4739 : ∀ G : MvPolynomial S ℂ, G ≠ 0 → MvPolynomial.rename (fun a : S => e a) G ∉ p :=
    fun G hG hmem => hcon ⟨G, hG, hmem⟩
  have key : ∀ G : MvPolynomial S ℂ,
      MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G =
        Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
    intro G
    calc MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G
        = MvPolynomial.aeval ((fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i)) ∘
            fun a : S => e a) G := rfl
      _ = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i))
            (MvPolynomial.rename (fun a : S => e a) G) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
          rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply]
  have hind : AlgebraicIndependent ℂ
      (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) := by
    rw [algebraicIndependent_iff]
    intro G hG
    by_contra eva_108
    apply h_le_4739 G eva_108
    rw [key, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hG
    exact hG
  have h1 := hind.cardinalMk_le_trdeg
  have trace_bound_of_entry_bounds : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤ n := by
    have h3 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤
        Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
    have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h4] at h3
  rw [Cardinal.mk_coe_finset] at h1
  have h5 := Cardinal.toNat_le_toNat h1 (lt_of_le_of_lt trace_bound_of_entry_bounds Cardinal.natCast_lt_aleph0)
  rw [Cardinal.toNat_natCast] at h5
  unfold AnalyticFieldExtensions_1.polynomial_ideal_complexity at hS
  omega

theorem zero_locus_antitone_1 {n : ℕ} {p q : Ideal (MvPolynomial (Fin n) ℂ)} (h : p ≤ q) {y : Fin n → ℂ}
    (hy : y ∈ complex_zero_locus_of_ideal q) : y ∈ complex_zero_locus_of_ideal p := fun F hF => hy F (h hF)

theorem reconstruction_of_coordinate_subset {n : ℕ} (h_arg_11055 : analytic_field_extension_principle) (h_arg_1710 : analytic_descent_1) (matrix_submodule_eq : prime_local_pairing_lower_bounds) (h_arg_2683 : AnalyticFieldExtensions_1.S.exists_valuation_exponent_multiple) (h_arg_10493 : analytic_field_condition_9)
    (hC : ∀ n : ℕ, PolynomialValueReconstruction n) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (T' : Finset (Fin n)) (hT' : coordinate_independence_mod_ideal p T') (q : ℕ → Ideal (MvPolynomial (Fin n) ℂ))
    (hq : ∀ m, (q m).IsPrime) (hpq : ∀ m, p ≤ q m)
    (hdi_100 : ∀ m, AnalyticFieldExtensions_1.local_derivation_defect (q m) < AnalyticFieldExtensions_1.local_derivation_defect p)
    (hno : ∀ m : ℕ, ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ m, ¬ ∀ y ∈ complex_zero_locus_of_ideal (q m), EllipticFunctionArithmetic.Bou_100 N y i k) : False := by
  have hG : ∀ S : Finset (Fin T'.card), ∃ G : MvPolynomial S ℂ, S.card = AnalyticFieldExtensions_1.polynomial_ideal_complexity p + 1 →
      G ≠ 0 ∧ MvPolynomial.rename (fun a : S => (T'.equivFin.symm a : Fin n)) G ∈ p := by
    intro S
    by_cases hS : S.card = AnalyticFieldExtensions_1.polynomial_ideal_complexity p + 1
    · obtain ⟨G, h1, h2⟩ := exists_nonzero_rename_mem_prime p (fun a => (T'.equivFin.symm a : Fin n)) S hS
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose G hG using hG
  let BoundedProjectionData : Finset ℂ := Finset.univ.biUnion (fun S => (G S).coeffs)
  let K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (BoundedProjectionData : Set ℂ)
  have h_loc_1432 : Countable K0 := countable_adjoin BoundedProjectionData
  have h_loc_11226 : K0.FG := fg_adjoin_finset_2 BoundedProjectionData
  have hx := fun m => h_arg_11055 n (q m) (hq m) K0 h_loc_1432
  choose x hxV h_loc_24686 hxg using hx
  have hxp : ∀ m, x m ∈ complex_zero_locus_of_ideal p := fun m => zero_locus_antitone_1 (hpq m) (hxV m)
  have h_loc_5812 : ∀ m, sInf {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal (q m)) r} < n + 1 := fun m =>
    Nat.lt_succ_of_le (Nat.sInf_le (analytic_extension_of_complex_set _))
  have hww : ∀ m, AnalyticFieldExtensions_1.polynomial_ideal_complexity (q m) < n + 1 := fun m => Nat.lt_succ_of_le (ideal_complexity_le_num_vars (q m))
  obtain ⟨⟨norm_leading_coeff_mul_le, exists_diagonalizing_matrix⟩, hrw⟩ := h_arg_10493 (Fin (n + 1) × Fin (n + 1))
    (fun m => (⟨sInf {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal (q m)) r}, h_loc_5812 m⟩, ⟨AnalyticFieldExtensions_1.polynomial_ideal_complexity (q m), hww m⟩))
  have h_loc_835 : ∀ᶠ m in hyp, sInf {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal (q m)) r} = norm_leading_coeff_mul_le.val ∧
      AnalyticFieldExtensions_1.polynomial_ideal_complexity (q m) = exists_diagonalizing_matrix.val := by
    filter_upwards [hrw] with m hm
    rw [Prod.mk.injEq] at hm
    exact ⟨congrArg Fin.val hm.1, congrArg Fin.val hm.2⟩
  let x' : ℕ → Fin T'.card → ℂ := fun m => exists_bounded_stabilizer_lift T' (x m)
  have h_loc_9143 : coordinate_sequence_condition_1 K0 x' norm_leading_coeff_mul_le.val exists_diagonalizing_matrix.val := by
    refine ⟨?_, ?_⟩
    · filter_upwards [h_loc_835] with m hm
      refine ⟨?_, ?_⟩
      · have eva_108 : {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal (q m)) r}.Nonempty := ⟨n, analytic_extension_of_complex_set _⟩
        have h1 := Nat.sInf_mem eva_108
        rw [hm.1] at h1
        have h2 := ((h_arg_1710 n (q m) (hq m) (x m) (hxV m) (hxg m)).2 norm_leading_coeff_mul_le.val).mp h1
        exact lift_preserves_coordinate_condition hT'.1 (hxp m) h2
      · rw [← hm.2]
        exact (h_loc_24686 m).trans (lift_zero_locus_field_condition h_arg_2683 matrix_submodule_eq hT'.1 (hxp m) K0)
    · intro N a b hab
      have exi_115 : ∀ᶠ m in hyp, N ≤ m :=
        Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite
          (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop N)
      filter_upwards [exi_115] with m hm orbit_height
      refine hno m _ (T'.equivFin.symm a).2 _ (T'.equivFin.symm b).2 N hm fun y hy => ⟨?_, ?_⟩
      · exact (h_arg_1710 n (q m) (hq m) (x m) (hxV m) (hxg m)).1 N _ _ orbit_height y hy
      · intro hab'
        have h_loc_6302 : a = b := T'.equivFin.symm.injective (Subtype.ext hab')
        rcases hab with h | h
        · exact absurd h_loc_6302 h
        · exact h
  have hC' := hC T'.card K0 h_loc_11226 x' norm_leading_coeff_mul_le.val exists_diagonalizing_matrix.val h_loc_9143
  have hrk : directional_dimension K0 (Set.range (coordinate_sequences x')) ≤ AnalyticFieldExtensions_1.polynomial_ideal_complexity p := by
    refine trdeg_bound_of_common_relations x' (AnalyticFieldExtensions_1.polynomial_ideal_complexity p) fun S hS => ?_
    obtain ⟨h1, h2⟩ := hG S hS
    have hsub : ((G S).coeffs : Set ℂ) ⊆ Set.range (algebraMap K0 ℂ) := fun c hc =>
      ⟨⟨c, IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, hc⟩))⟩, rfl⟩
    obtain ⟨F, hF⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
    refine ⟨F, fun hF0 => ?_, fun k => ?_⟩
    · rw [hF0, map_zero] at hF
      exact h1 hF.symm
    · rw [← MvPolynomial.aeval_map_algebraMap (A := ℂ), hF]
      have h3 : (fun a : S => x' k a) = (x k ∘ fun a : S => (T'.equivFin.symm a : Fin n)) := rfl
      rw [h3, ← MvPolynomial.aeval_rename]
      exact hxV k _ (hpq k h2)
  obtain ⟨m, hm⟩ := h_loc_835.exists
  have h1 := hdi_100 m
  unfold AnalyticFieldExtensions_1.local_derivation_defect at h1
  rw [hm.1, hm.2, ← hT'.2] at h1
  have h2 : ((T'.card + exists_diagonalizing_matrix.val : ℕ) : ℕ∞) ≤ ((norm_leading_coeff_mul_le.val + AnalyticFieldExtensions_1.polynomial_ideal_complexity p : ℕ) : ℕ∞) := by
    push_cast
    exact hC'.trans (add_le_add le_rfl hrk)
  have h3 : T'.card + exists_diagonalizing_matrix.val ≤ norm_leading_coeff_mul_le.val + AnalyticFieldExtensions_1.polynomial_ideal_complexity p := by exact_mod_cast h2
  omega

theorem dedekind_arithmetic_of_extension_conditions (h_arg_11055 : analytic_field_extension_principle) (h_arg_1710 : analytic_descent_1) (matrix_submodule_eq : prime_local_pairing_lower_bounds) (h_arg_2683 : AnalyticFieldExtensions_1.S.exists_valuation_exponent_multiple) (h_arg_10493 : analytic_field_condition_9) : finite_witnesses_for_derivation_defect_drop := by
  intro hC n p hp T' hT'
  refine ⟨bounded_correspondence_on_zero_locus h_arg_11055 h_arg_1710 p hp T' hT', ?_⟩
  by_contra hcon
  have hq : ∀ X : ℕ, ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ p ≤ q ∧
      AnalyticFieldExtensions_1.local_derivation_defect q < AnalyticFieldExtensions_1.local_derivation_defect p ∧
        ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ X, ¬ ∀ y ∈ complex_zero_locus_of_ideal q, EllipticFunctionArithmetic.Bou_100 N y i k := by
    intro X
    by_contra h'
    apply hcon
    refine ⟨X, fun q hq hpq hdi_100 => ?_⟩
    by_contra h''
    exact h' ⟨q, hq, hpq, hdi_100, fun i hi k hk N hN szp_100 => h'' ⟨i, hi, k, hk, N, hN, szp_100⟩⟩
  choose q hqp hpq hdi_100 hno using hq
  exact reconstruction_of_coordinate_subset h_arg_11055 h_arg_1710 matrix_submodule_eq h_arg_2683 h_arg_10493 hC p T' hT' q hqp hpq hdi_100 hno

noncomputable def bivariate_substitution {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) :
    MvPolynomial (Fin n) ℂ :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i))
    (MvPolynomial.X k) Φ

theorem eval_binary_substitution {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) (y : Fin n → ℂ) :
    MvPolynomial.eval y (bivariate_substitution Φ i k) = Polynomial.evalEval (y i) (y k) Φ := by
  unfold bivariate_substitution
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval y).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) =
        Polynomial.evalRingHom (y i) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  rw [hc]
  induction Φ using Polynomial.induction_on with
  | C a => simp [Polynomial.evalEval]
  | add f g hf hg => simp only [Polynomial.eval₂_add, hf, hg, Polynomial.evalEval_add]
  | monomial k a _ => simp [Polynomial.evalEval]

theorem mem_locus_of_regularity {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime)
    (F : MvPolynomial (Fin n) ℂ) (hF : ∀ y ∈ complex_zero_locus_of_ideal q, MvPolynomial.eval y F = 0) : F ∈ q := by
  have h := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) q
  rw [hq.radical] at h
  rw [← h, MvPolynomial.mem_vanishingIdeal_iff]
  intro y hy
  simpa [MvPolynomial.coe_aeval_eq_eval] using hF y hy

theorem zero_locus_nonempty_of_prime {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) :
    (complex_zero_locus_of_ideal q).Nonempty := by
  by_contra eva_108
  rw [Set.not_nonempty_iff_eq_empty] at eva_108
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ q :=
    mem_locus_of_regularity hq 1 (fun y hy => by rw [eva_108] at hy; exact absurd hy (Set.notMem_empty y))
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)

theorem exists_ideal_lift_data {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : ∃ T', coordinate_independence_mod_ideal p T' := by
  have eva_108 : {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal p) r}.Nonempty := ⟨n, analytic_extension_of_complex_set _⟩
  obtain ⟨T, hT, commuting_matrix_polynomial_relation⟩ := Nat.sInf_mem eva_108
  exact ⟨T, commuting_matrix_polynomial_relation, le_antisymm hT (Nat.sInf_le ⟨T, le_rfl, commuting_matrix_polynomial_relation⟩)⟩

theorem exists_finite_lower_defect_cover {n : ℕ} (h_loc_15053 : exists_bounded_algebraic_correspondence_1) (e : ℤ) (p : Ideal (MvPolynomial (Fin n) ℂ)) :
    p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ AnalyticFieldExtensions_1.local_derivation_defect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → AnalyticFieldExtensions_1.local_derivation_defect q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
  induction p using WellFoundedGT.induction with
  | _ p ih =>
  intro hp
  by_cases hd : AnalyticFieldExtensions_1.local_derivation_defect p < e
  · refine ⟨{p}, ?_, fun q _ hpq _ => ⟨p, Finset.mem_singleton_self p, hpq⟩⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact ⟨hp, le_rfl, hd⟩
  rw [not_lt] at hd
  obtain ⟨T', hT'⟩ := exists_ideal_lift_data p
  obtain ⟨hno, X, hX⟩ := h_loc_15053 n p hp T' hT'
  let S : Finset (Fin n × Fin n × ℕ) :=
    (T' ×ˢ T' ×ˢ Finset.Icc 1 X).filter (fun a => a.1 = a.2.1 → 2 ≤ a.2.2)
  have key : ∀ a ∈ S, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ AnalyticFieldExtensions_1.local_derivation_defect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → AnalyticFieldExtensions_1.local_derivation_defect q < e →
          (∀ y ∈ complex_zero_locus_of_ideal q, EllipticFunctionArithmetic.Bou_100 a.2.2 y a.1 a.2.1) → ∃ q' ∈ Qs, q' ≤ q := by
    rintro ⟨i, k, N⟩ ha
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
    obtain ⟨⟨hi, hk, hN1, -⟩, h_exists_120⟩ := ha
    obtain ⟨Φ, -, hΦ⟩ := EllipticFunctionArithmetic.J.elliptic_polynomial_identity_1 N hN1
    let I : Ideal (MvPolynomial (Fin n) ℂ) := p ⊔ Ideal.span {bivariate_substitution Φ i k}
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    have hnot : bivariate_substitution Φ i k ∉ p := by
      intro hmem
      refine hno i hi k hk N fun y hy => ⟨?_, h_exists_120⟩
      have h0 := hy _ hmem
      rw [← hΦ, ← eval_binary_substitution]
      simpa [MvPolynomial.coe_aeval_eq_eval] using h0
    have grading_compatibility_of_conjugation : ∀ P ∈ hfin.toFinset, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ AnalyticFieldExtensions_1.local_derivation_defect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → P ≤ q → AnalyticFieldExtensions_1.local_derivation_defect q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
      intro P hP
      rw [Set.Finite.mem_toFinset] at hP
      have hPprime : P.IsPrime := hP.1.1
      have hIP : I ≤ P := hP.1.2
      have hpP : p ≤ P := le_trans le_sup_left hIP
      have h_mem_578 : bivariate_substitution Φ i k ∈ P :=
        hIP (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      have hlt : p < P := lt_of_le_of_ne hpP (fun h => hnot (h ▸ h_mem_578))
      obtain ⟨Qs, h1, h2⟩ := ih P hlt hPprime
      exact ⟨Qs, fun q hq => ⟨(h1 q hq).1, hlt.le.trans (h1 q hq).2.1, (h1 q hq).2.2⟩, h2⟩
    choose f hf1 hf2 using grading_compatibility_of_conjugation
    refine ⟨hfin.toFinset.attach.biUnion (fun P => f P.1 P.2), ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨P, -, h_loc_17231⟩ := hq
      exact hf1 P.1 P.2 q h_loc_17231
    · intro q hq hpq hdi_100 hrel
      have h_mem_2074 : bivariate_substitution Φ i k ∈ q := by
        refine mem_locus_of_regularity hq _ fun y hy => ?_
        rw [eval_binary_substitution, hΦ]
        exact (hrel y hy).1
      have hIq : I ≤ q := sup_le hpq (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact h_mem_2074)
      obtain ⟨P, h_loc_2095, h_loc_3991⟩ := Ideal.exists_minimalPrimes_le hIq
      have h_loc_5735 : P ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr h_loc_2095
      obtain ⟨q', h_mem_1549, h_loc_10235⟩ := hf2 P h_loc_5735 q hq h_loc_3991 hdi_100
      exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨P, h_loc_5735⟩, Finset.mem_attach _ _, h_mem_1549⟩, h_loc_10235⟩
  choose g hg1 hg2 using key
  refine ⟨S.attach.biUnion (fun a => g a.1 a.2), ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨a, -, hqa⟩ := hq
    exact hg1 a.1 a.2 q hqa
  · intro q hq hpq hdi_100
    obtain ⟨i, hi, k, hk, N, hNX, hrel⟩ := hX q hq hpq (lt_of_lt_of_le hdi_100 hd)
    obtain ⟨frame_residual, hy0⟩ := zero_locus_nonempty_of_prime hq
    have hN1 : 1 ≤ N := (hrel frame_residual hy0).one_le_log_norm_discr_sum
    have hmem : ((i, k, N) : Fin n × Fin n × ℕ) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hi, hk, hN1, hNX⟩, (hrel frame_residual hy0).2⟩
    obtain ⟨q', h_arg_11931, h_loc_10235⟩ := hg2 _ hmem q hq hpq hdi_100 hrel
    exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, h_arg_11931⟩, h_loc_10235⟩

theorem analytic_subfield_property : AnalyticFieldExtensions_1.Z.analytic_subfield_condition := fun h_loc_15053 _ p hp e => exists_finite_lower_defect_cover h_loc_15053 e p hp

noncomputable def homogeneous_relation_matrix {n : ℕ} (x : Fin n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.eval x)

theorem point_ideal_is_prime {n : ℕ} (x : Fin n → ℂ) : (homogeneous_relation_matrix x).IsPrime := RingHom.ker_isPrime _

theorem eq_of_mem_point_zero_locus {n : ℕ} {x y : Fin n → ℂ} (hy : y ∈ complex_zero_locus_of_ideal (homogeneous_relation_matrix x)) : y = x := by
  funext i
  have h := hy (MvPolynomial.X i - MvPolynomial.C (x i)) (by simp [homogeneous_relation_matrix, RingHom.mem_ker])
  simpa [sub_eq_zero] using h

theorem ideal_le_relations_of_mem_zero_locus {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ} (hx : x ∈ complex_zero_locus_of_ideal p) :
    p ≤ homogeneous_relation_matrix x := by
  intro F hF
  have h := hx F hF
  simpa [homogeneous_relation_matrix, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h

theorem mem_zero_locus_of_le_point_ideal {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ}
    (h : q ≤ homogeneous_relation_matrix x) : x ∈ complex_zero_locus_of_ideal q := by
  intro F hF
  have h' := h hF
  simpa [homogeneous_relation_matrix, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h'

theorem point_defect_nonpos_of_cm {n : ℕ} {x : Fin n → ℂ} (commute_adjoin_of_commute_pow : ∀ i, IsCM_1 (x i)) :
    AnalyticFieldExtensions_1.local_derivation_defect (homogeneous_relation_matrix x) ≤ 0 := by
  have h0 : AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal (homogeneous_relation_matrix x)) 0 :=
    ⟨∅, by simp, fun i => Or.inl ⟨x i, commute_adjoin_of_commute_pow i, fun y hy => by rw [eq_of_mem_point_zero_locus hy]⟩⟩
  have hs : sInf {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (complex_zero_locus_of_ideal (homogeneous_relation_matrix x)) r} = 0 := Nat.sInf_eq_zero.2 (Or.inl h0)
  unfold AnalyticFieldExtensions_1.local_derivation_defect
  rw [hs]
  simp

theorem analytic_intermediate_field : AnalyticFieldExtensions_1.Z.analytic_field_uniformity := by
  intro int_109 A B hA hU n p hp
  obtain ⟨Qs, hQs, hcov⟩ := int_109 A B hA hU n p hp 1
  refine ⟨Qs, fun q hq => ⟨(hQs q hq).1, (hQs q hq).2.1, ?_⟩, ?_⟩
  · have := (hQs q hq).2.2
    omega
  · intro x hx commute_adjoin_of_commute_pow
    obtain ⟨q', hq', hle⟩ := hcov (homogeneous_relation_matrix x) (point_ideal_is_prime x) (ideal_le_relations_of_mem_zero_locus hx)
      (lt_of_le_of_lt (point_defect_nonpos_of_cm commute_adjoin_of_commute_pow) one_pos)
    exact ⟨q', hq', mem_zero_locus_of_le_point_ideal hle⟩

theorem analytic_extension_principle : AnalyticFieldExtensions_1.Z.analytic_independence_condition_3 := by
  intro h_arg_3 h_arg_10247 h_loc_18133 hK1 hK2 h_loc_1336 polynomial_extension h_loc_15053 h_loc_2182 A B hA hU
  exact h_loc_2182 (h_loc_15053 (reconstruction_of_analytic_extension hA hU (h_loc_18133 h_arg_3) h_arg_10247 hK1 hK2 h_loc_1336 polynomial_extension))

theorem analytic_field_relation : AnalyticFieldExtensions_1.Z.analytic_specialization_condition_1 := by
  intro h_arg_3 h_arg_10247 h_loc_18133 hK1 hK2 h_loc_1336 polynomial_extension h_loc_15053 h_loc_2182 h_arg_7430 A B hA hU
  exact h_arg_7430 (h_loc_2182 (h_loc_15053 (reconstruction_of_analytic_extension hA hU (h_loc_18133 h_arg_3) h_arg_10247 hK1 hK2 h_loc_1336 polynomial_extension)))

theorem analytic_extension_bound : AnalyticFieldExtensions_1.Z.analytic_relation_condition_8 := by
  intro h_arg_3 h_arg_10247 h_loc_18133 hK1 hK2 h_loc_1336 polynomial_extension h_loc_15053 h_loc_2182 h_loc_7295
  exact h_loc_7295 (analytic_extension_principle h_arg_3 h_arg_10247 h_loc_18133 hK1 hK2 h_loc_1336 polynomial_extension h_loc_15053 h_loc_2182)

end AnalyticFieldExtensions_1.Z.GeometricAuxiliaryHypotheses
