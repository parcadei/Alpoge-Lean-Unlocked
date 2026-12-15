module
public import P.EvaluateIndexedCoordinates_M62515
public import P.BoundedDegreeRepresentation_M12240
public import P.DerivationTangent_M31915
public import P.IndicatorTransformMono_M52448
public import P.IndependentEvaluationCriterion_M47618
import P.ResidueCongrMul_M43385
import P.AdjoinEqTopOfConsecutiveOrders_M71365
import P.ExistsAnalyticInverseAdd_M16151

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1 IntermediateFieldPolynomials

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem homogeneous_family_size_estimate {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {deg : ι → ℕ} (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : HomogeneousMatrixFamily ρ)
    (hlo_122 : effective_coset_condition_1 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ}
    (hs : (specialise_1 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀)
    (scaled_root_bound : Field.absolute_height_condition_37 G) :
    ∃ (N : ℕ) (𝒢 : Finset intermediate_field_matrix_condition_8.Z.K) (S : Finset k) (R : ℕ), 0 < N ∧ N ≤ G^[8] intermediate_field_matrix_condition_8.m ∧
      R ≤ G^[11] intermediate_field_matrix_condition_8.m ∧ S.card ≤ G^[11] intermediate_field_matrix_condition_8.m ∧
      (∀ c ∈ S, ∃ p : MvPolynomial Unit ℤ,
        p ≠ 0 ∧ Bounded_1 (G^[11] intermediate_field_matrix_condition_8.m) p ∧ aeval (fun _ => c) p = 0) ∧
      Field.subgroup_growth_condition (G^[11] intermediate_field_matrix_condition_8.m) (fun t : intermediate_field_matrix_condition_8.T => intermediate_field_matrix_condition_8.w t) 𝒢 ∧
      ∀ φ : w_arith.V.FieldValuedPoint intermediate_field_matrix_condition_8.Z.K F, intermediate_field_matrix_condition_8.Z.field_valued_point_coordinate_condition 𝒢 z φ →
      (∀ i, intermediate_field_matrix_condition_8.w i ∈ φ.A ∧ φ.val (intermediate_field_matrix_condition_8.w i) = marked_coordinates θ qs e z o i) →
        (fun I => φ.val (intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I)) ≠ 0 ∧
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          (e : ℝ) * Real.log (⨆ l, v (z l / z o)) +
              N * Real.log (⨆ I, v (φ.val (intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I))) -
              Real.log (v (aeval (fun l => z l / z o) (specialise_1 θ qs))) ≤
            N * Real.log (point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e φ v b) +
              Real.log ((if IsNonarchimedean v then 1 else (R : ℝ)) *
                max 1 (⨆ c : S, v (algebraMap k F c))) := by
  have hgm : g < intermediate_field_matrix_condition_8.m := (hG.weight_lt_of_boundary_bound g).trans_le (hm₀.trans intermediate_field_matrix_condition_8.index_and_power_bounds)
  have hr : r + 1 ≤ intermediate_field_matrix_condition_8.m := hlo_122.succ_rank_le_genus.trans hgm.le
  have h_le_6218 : ω.g ≤ intermediate_field_matrix_condition_8.m := hlo_122.exists_filtration_index.trans hgm.le
  have hθ := hlo_122.adjoin_eq_top_of_consecutive_orders
  have hc := hlo_122.exists_bounded_coeff_lift
  have hg : g ≤ G intermediate_field_matrix_condition_8.m := hgm.le.trans (hG.weight_lt_of_boundary_bound _).le
  set t := aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs) with ht
  set W := extension_coordinates intermediate_field_matrix_condition_8.Z ω with hW
  set N := G^[6] intermediate_field_matrix_condition_8.m with hN
  obtain ⟨I₀, hI₀⟩ : ∃ I, intermediate_field_matrix_condition_8.Z.row_100 W I ≠ 0 :=
    independent_evaluation_criterion W (number_field_extension_condition_holds_14 k r ι ρ deg hρ ω intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.eqns).2.1
  have h_loc_8800 : ∀ (b : Fin (r + 1)) I, intermediate_field_matrix_condition_8.Z.row_100 W I ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b := fun b I =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  let quot : B → intermediate_field_matrix_condition_8.Z.K → (Fin intermediate_field_matrix_condition_8.Z.n → Fin ω.g) → intermediate_field_matrix_condition_8.Z.K := fun b f₀ I =>
    (intermediate_field_matrix_condition_8.Z.row_100 W I / f₀) ^ N / intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b)
  have hquot : ∀ (b : B) (f₀ : intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b) (I : Fin intermediate_field_matrix_condition_8.Z.n → Fin ω.g),
      ∃ S : Finset intermediate_field_matrix_condition_8.Z.K, f₀.1 ≠ 0 →
      Field.subgroup_growth_condition (G^[8] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y S ∧ (∀ a ∈ S, a ∈ gen intermediate_field_matrix_condition_8.extension_complexity_bound) ∧
      ∀ (F' : Type) [Field F'] (p : w_arith.V.FieldValuedPoint intermediate_field_matrix_condition_8.Z.K F'), (∀ a ∈ S, a ∈ p.A) →
        (∀ i, intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀.1 i ∈ p.A) → quot b f₀.1 I ∈ p.A →
        ∀ (w : AbsoluteValue F' ℝ) (μ' : ℝ), 1 ≤ μ' → (∀ a ∈ S, w (p.val a) ≤ μ') →
        (∀ i, w (p.val (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀.1 i)) ≤ 1) →
        w (p.val (quot b f₀.1 I)) ≤ G^[8] intermediate_field_matrix_condition_8.m * μ' ∧
          (IsNonarchimedean w → w (p.val (quot b f₀.1 I)) ≤ μ') := by
    intro b f₀ I
    by_cases h0 : f₀.1 = 0
    · exact ⟨∅, fun h => absurd h0 h⟩
    · have h_le_4445 : G^[5] intermediate_field_matrix_condition_8.m ≤ G^[7] intermediate_field_matrix_condition_8.m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
      obtain ⟨S, hS⟩ := scaled_root_bound intermediate_field_matrix_condition_8.reconstruction_field (G^[7] intermediate_field_matrix_condition_8.m) Unit _ intermediate_field_matrix_condition_8.extension_complexity_bound (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀.1)
        (quot b f₀.1 I) (invariant_siegel_family_mono_1 h_le_4445 (intermediate_field_matrix_condition_8.intermediate_matrix_complexity_bound hG hr))
        (invariant_siegel_family_mono_1 h_le_4445 (intermediate_field_matrix_condition_8.bounded_specialization_criterion hG h_loc_23921 hr hg h_le_6218 hc hs log_height_le_of_size_bound hB b f₀.2 h0).1)
        (intermediate_field_matrix_condition_8.homogeneous_specialization_bound hG h_loc_23921 hr hg hc hs log_height_le_of_size_bound hB b f₀.2 h0 I)
        (intermediate_field_matrix_condition_8.homogeneous_matrix_family_bound hG h_loc_23921 hr hθ hρ hg h_le_6218 hc hs log_height_le_of_size_bound hB b f₀.2 h0 I)
      exact ⟨S, fun _ => hS⟩
  choose regular_level_log_bounds h_arg_153 using hquot
  have positive_matrix_family_data : ∀ a : intermediate_field_matrix_condition_8.Z.K, ∃ c : k, a ∈ gen intermediate_field_matrix_condition_8.extension_complexity_bound → algebraMap k intermediate_field_matrix_condition_8.Z.K c = a :=
    fun a => by
      by_cases ha : a ∈ gen intermediate_field_matrix_condition_8.extension_complexity_bound
      · obtain ⟨c, hc⟩ := intermediate_field_matrix_condition_8.exists_scalar_preimage ha
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose pull positive_matrix_family_data using positive_matrix_family_data
  let nonzero : ∀ b : B, Finset (intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b) := fun b =>
    Finset.univ.filter fun f₀ => f₀.1 ≠ 0
  let S : Finset k := Finset.univ.biUnion fun b : B => (nonzero b).biUnion fun f₀ =>
    Finset.univ.biUnion fun I => (regular_level_log_bounds b f₀ I).image pull
  let 𝒢 : Finset intermediate_field_matrix_condition_8.Z.K := insert (intermediate_field_matrix_condition_8.Z.row_100 W I₀)⁻¹ (Finset.univ.biUnion fun b : B =>
    intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b ∪ (nonzero b).biUnion fun f₀ =>
      (intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b).image (· / f₀.1) ∪ Finset.univ.image fun I => quot b f₀.1 I)
  have h_mem_1422 : (intermediate_field_matrix_condition_8.Z.row_100 W I₀)⁻¹ ∈ 𝒢 := Finset.mem_insert_self _ _
  have h_loc_15476 : ∀ (b : B) {f}, f ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b → f ∈ 𝒢 := fun b f hf =>
    Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_union_left _ hf⟩)
  have h_loc_17829 : ∀ (b : B) (f₀ : intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b) {f}, f₀.1 ≠ 0 →
      f ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b → f / f₀.1 ∈ 𝒢 :=
    fun b f₀ f h0 hf => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩)⟩)
  have h_loc_23575 : ∀ (b : B) (f₀ : intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b) (I), f₀.1 ≠ 0 → quot b f₀.1 I ∈ 𝒢 :=
    fun b f₀ I h0 => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))⟩)⟩)
  have hI : Fintype.card (Fin intermediate_field_matrix_condition_8.Z.n → Fin ω.g) ≤ G intermediate_field_matrix_condition_8.m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.pow_le_span_bounded_monomials (i := 0) h_le_6218 ((Nat.le_succ_of_le intermediate_field_matrix_condition_8.scale_error_le_fourth_pow).trans hr)
  have h_loc_23789 : ∀ b : B, (nonzero b).card ≤ G^[3] intermediate_field_matrix_condition_8.m := fun b =>
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact intermediate_field_matrix_condition_8.card_marked_indices_le_iterate hG hr h_le_6218 t b)
  have weight_le : (Finset.univ : Finset B).card ≤ intermediate_field_matrix_condition_8.m := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Finset.card_le_univ B).trans (by simpa using hr)
  refine ⟨N, 𝒢, S, G^[8] intermediate_field_matrix_condition_8.m, lt_of_lt_of_le (by omega) (hG.le_iterate_of_growth 6 _),
    hG.iterate_le_size_add_mul (by norm_num) le_rfl, hG.iterate_le_size_add_mul (by norm_num) le_rfl, ?_, ?_, ?_, ?_⟩
  · have h_le_7295 : ∀ b f₀ I, f₀ ∈ nonzero b → (regular_level_log_bounds b f₀ I).card ≤ G^[8] intermediate_field_matrix_condition_8.m :=
      fun b f₀ I h => (h_arg_153 b f₀ I (Finset.mem_filter.mp h).2).1.1
    have h_loc_102 : G intermediate_field_matrix_condition_8.m * G^[8] intermediate_field_matrix_condition_8.m ≤ G^[9] intermediate_field_matrix_condition_8.m :=
      hG.mat_101 (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) le_rfl
    have hlo_156 : G^[3] intermediate_field_matrix_condition_8.m * (G intermediate_field_matrix_condition_8.m * G^[8] intermediate_field_matrix_condition_8.m) ≤ G^[10] intermediate_field_matrix_condition_8.m :=
      hG.mat_101 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) h_loc_102
    have h_loc_5274 : intermediate_field_matrix_condition_8.m * (G^[3] intermediate_field_matrix_condition_8.m * (G intermediate_field_matrix_condition_8.m * G^[8] intermediate_field_matrix_condition_8.m)) ≤ G^[11] intermediate_field_matrix_condition_8.m :=
      hG.mat_101 (hG.le_iterate_of_growth 10 _) hlo_156
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
      ((Nat.mul_le_mul weight_le le_rfl).trans h_loc_5274)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ hf₀ => ?_).trans
      (Nat.mul_le_mul (h_loc_23789 b) le_rfl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun I _ =>
      Finset.card_image_le.trans (h_le_7295 b f₀ I hf₀)).trans (Nat.mul_le_mul ?_ le_rfl)
    simpa using hI
  · intro c hc'
    simp only [S, nonzero, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc'
    obtain ⟨b, f₀, hf₀, I, a, ha, rfl⟩ := hc'
    obtain ⟨h_loc_20058, hgen, -⟩ := h_arg_153 b f₀ I hf₀
    have hac := positive_matrix_family_data a (hgen a ha)
    have halg : IsAlgebraic ℚ a :=
      hac ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (pull a)).algebraMap
    obtain ⟨p, hp0, hpb, hpa⟩ := exists_bounded_annihilating_polynomial intermediate_field_matrix_condition_8.indep (h_loc_20058.2 a ha) halg
    refine ⟨p, hp0, Bounded_1.mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl) hpb,
      (algebraMap k intermediate_field_matrix_condition_8.Z.K).injective ?_⟩
    rw [map_zero, ← hpa]
    conv_rhs => rw [← hac]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hsize := fun (b : B) {f} (hf : f ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b) =>
      intermediate_field_matrix_condition_8.homogeneous_specialization_bound_1 hG h_loc_23921 hr hg hc hs log_height_le_of_size_bound hB b hf
    have h_le_3817 : 1 ≤ G^[4] intermediate_field_matrix_condition_8.m := le_trans (by omega) (hr.trans (hG.le_iterate_of_growth 4 _))
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : G^[3] intermediate_field_matrix_condition_8.m + G intermediate_field_matrix_condition_8.m ≤ G^[4] intermediate_field_matrix_condition_8.m :=
        hG.lev_100 le_rfl (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)
      have h5 : G^[3] intermediate_field_matrix_condition_8.m * G^[4] intermediate_field_matrix_condition_8.m ≤ G^[5] intermediate_field_matrix_condition_8.m :=
        hG.mat_101 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) le_rfl
      have abv_100 : G^[3] intermediate_field_matrix_condition_8.m + G^[3] intermediate_field_matrix_condition_8.m * G^[4] intermediate_field_matrix_condition_8.m ≤ G^[6] intermediate_field_matrix_condition_8.m :=
        hG.lev_100 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) h5
      have h7 : intermediate_field_matrix_condition_8.m * G^[6] intermediate_field_matrix_condition_8.m ≤ G^[7] intermediate_field_matrix_condition_8.m := hG.mat_101 (hG.le_iterate_of_growth 6 _) le_rfl
      have h_loc_9582 : G^[7] intermediate_field_matrix_condition_8.m + 1 ≤ G^[11] intermediate_field_matrix_condition_8.m :=
        (Nat.add_le_add_right (hG.iterate_le_size_add_mul (i := 7) (j := 10) (by norm_num) le_rfl) 1).trans
          ((hG.weight_lt_of_boundary_bound _).trans_le (by rw [← Function.iterate_succ_apply' G 10 intermediate_field_matrix_condition_8.m]))
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ?_ 1) h_loc_9582)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
        ((Nat.mul_le_mul weight_le le_rfl).trans h7)
      refine (Finset.card_union_le _ _).trans
        (le_trans (Nat.add_le_add (intermediate_field_matrix_condition_8.card_marked_indices_le_iterate hG hr h_le_6218 t b) ?_) abv_100)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ _ => ?_).trans
        (Nat.mul_le_mul (h_loc_23789 b) le_rfl)
      refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
        (Finset.card_image_le.trans (intermediate_field_matrix_condition_8.card_marked_indices_le_iterate hG hr h_le_6218 t b))
        (Finset.card_image_le.trans ?_)) h4)
      simpa using hI
    · simp only [𝒢, nonzero, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨b, hy | ⟨f₀, eq_zero_of_rat_mul_integral, ⟨f, hf, rfl⟩ | ⟨I, rfl⟩⟩⟩
      · have h := hsize ⟨o, (hB o).mpr intermediate_field_matrix_condition_8.chart_coordinate_ne_zero⟩ (h_loc_8800 o I₀)
        exact Alg_102.mono (hG.iterate_le_size_add_mul (i := 5) (by norm_num) le_rfl)
          (h_loc_23921.alg_size_arithmetic.exi_104 h)
      · exact Alg_102.mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl) (hsize b hy)
      · exact Alg_102.mono (hG.iterate_le_size_add_mul (i := 5) (by norm_num) le_rfl)
          (bounded_quotient_algebraic_size h_loc_23921 _ h_le_3817 (hsize b hf) (hsize b f₀.2) eq_zero_of_rat_mul_integral)
      · exact Alg_102.mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
          (intermediate_field_matrix_condition_8.homogeneous_specialization_bound hG h_loc_23921 hr hg hc hs log_height_le_of_size_bound hB b f₀.2 eq_zero_of_rat_mul_integral I)
  · intro φ h_loc_14065 h_loc_16884
    have h_loc_25006 := PointedFieldExtension.field_valued_point_coordinate_condition.map_inv_of_mem _ h_loc_14065
      (h_loc_15476 ⟨o, (hB o).mpr intermediate_field_matrix_condition_8.chart_coordinate_ne_zero⟩ (h_loc_8800 o I₀)) h_mem_1422 hI₀
    refine ⟨fun h => h_loc_25006.1 (congrFun h I₀), fun v b hb => ?_⟩
    have h_lt_748 : 0 < v (z o) := v.pos intermediate_field_matrix_condition_8.chart_coordinate_ne_zero
    have hzb : z b ≠ 0 := fun h => by
      have h1 := hb o
      rw [h, map_zero] at h1
      exact absurd h1 (not_le.mpr h_lt_748)
    let add_le_of_power_bounds : B := ⟨b, (hB b).mpr hzb⟩
    obtain ⟨f₀, hf₀, hmax⟩ :=
      Finset.exists_max_image (intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b) (fun f => v (φ.val f)) ⟨_, h_loc_8800 b I₀⟩
    obtain ⟨I₁, -, h_loc_16466⟩ := Finset.exists_max_image Finset.univ
      (fun I => v (φ.val (intermediate_field_matrix_condition_8.Z.row_100 W I))) ⟨I₀, Finset.mem_univ _⟩
    have h_loc_17620 : 0 < v (φ.val (intermediate_field_matrix_condition_8.Z.row_100 W I₀)) := v.pos h_loc_25006.1
    have hY : 0 < v (φ.val f₀) := h_loc_17620.trans_le (hmax _ (h_loc_8800 b I₀))
    have hX : 0 < v (φ.val (intermediate_field_matrix_condition_8.Z.row_100 W I₁)) := h_loc_17620.trans_le (h_loc_16466 _ (Finset.mem_univ _))
    have eq_zero_of_rat_mul_integral : f₀ ≠ 0 := fun h => by
      rw [h, w_arith.V.FieldValuedPoint.place_val_zero, map_zero] at hY
      exact lt_irrefl _ hY
    obtain ⟨-, hgen, hbound⟩ := h_arg_153 add_le_of_power_bounds ⟨f₀, hf₀⟩ I₁ eq_zero_of_rat_mul_integral
    have hSA : ∀ a ∈ regular_level_log_bounds add_le_of_power_bounds ⟨f₀, hf₀⟩ I₁, a ∈ φ.A ∧ φ.val a = algebraMap k F (pull a) :=
      fun a ha => by
        have h := h_loc_14065.2.2.2 (pull a)
        rw [positive_matrix_family_data a (hgen a ha)] at h
        exact h
    have h_mem_2308 : ∀ a ∈ regular_level_log_bounds add_le_of_power_bounds ⟨f₀, hf₀⟩ I₁, pull a ∈ S := fun a ha =>
      Finset.mem_biUnion.mpr ⟨add_le_of_power_bounds, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨f₀, hf₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_zero_of_rat_mul_integral⟩,
        Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩⟩⟩
    have hζ : ∀ l, v (z l / z o) ≤ v (z b / z o) := fun l => by
      rw [map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right (hb l) h_lt_748.le
    have prime_measure_eq_1 : 0 < v (z b / z o) := v.pos (div_ne_zero hzb intermediate_field_matrix_condition_8.chart_coordinate_ne_zero)
    have noe_100 := hbound F φ (fun a ha => (hSA a ha).1) (fun i => ?_)
      (h_loc_14065.2.1 _ (h_loc_23575 add_le_of_power_bounds ⟨f₀, hf₀⟩ I₁ eq_zero_of_rat_mul_integral)) v (max 1 (⨆ c : S, v (algebraMap k F c)))
      (le_max_left _ _) (fun a ha => ?_) (fun i => ?_)
    rotate_left
    · rcases i with l | ⟨f, hf⟩
      · exact (h_loc_16884 _).1
      · exact h_loc_14065.2.1 _ (h_loc_17829 add_le_of_power_bounds ⟨f₀, hf₀⟩ eq_zero_of_rat_mul_integral hf)
    · rw [(hSA a ha).2]
      exact le_max_of_le_right (le_ciSup (f := fun c : S => v (algebraMap k F c))
        (Finite.bddAbove_range _) (⟨pull a, h_mem_2308 a ha⟩ : S))
    · rcases i with l | ⟨f, hf⟩
      · change v (φ.val (intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l add_le_of_power_bounds))) ≤ 1
        rw [(h_loc_16884 _).2]
        change v ((z l / z o) / (z b / z o)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hζ l) prime_measure_eq_1.le
      · change v (φ.val (f / f₀)) ≤ 1
        have h1 : φ.val (f / f₀ * f₀) = φ.val (f / f₀) * φ.val f₀ :=
          φ.residue_congr_mul (h_loc_14065.2.1 _ (h_loc_17829 add_le_of_power_bounds ⟨f₀, hf₀⟩ eq_zero_of_rat_mul_integral hf)) (h_loc_14065.2.1 _ (h_loc_15476 add_le_of_power_bounds hf₀))
        rw [div_mul_cancel₀ _ eq_zero_of_rat_mul_integral] at h1
        have h2 : v (φ.val f) ≤ v (φ.val f₀) := hmax f hf
        rw [h1, map_mul] at h2
        exact (mul_le_iff_le_one_left hY).mp h2
    have h_loc_4518 : ⨆ l, v (z l / z o) = v (z b / z o) :=
      le_antisymm (ciSup_le hζ)
        (le_ciSup (f := fun l => v (z l / z o)) (Finite.bddAbove_range _) b)
    have : Nonempty (Fin intermediate_field_matrix_condition_8.Z.n → Fin ω.g) := ⟨I₀⟩
    have h_loc_24196 : ⨆ I, v (φ.val (intermediate_field_matrix_condition_8.Z.row_100 W I)) = v (φ.val (intermediate_field_matrix_condition_8.Z.row_100 W I₁)) :=
      le_antisymm (ciSup_le fun I => h_loc_16466 I (Finset.mem_univ _))
        (le_ciSup (f := fun I => v (φ.val (intermediate_field_matrix_condition_8.Z.row_100 W I))) (Finite.bddAbove_range _) I₁)
    have h_loc_4271 : point_absolute_value_condition intermediate_field_matrix_condition_8.Z ω t e φ v b = v (φ.val f₀) := by
      have : Nonempty (intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b) := ⟨⟨f₀, hf₀⟩⟩
      exact le_antisymm (ciSup_le fun f => hmax f f.2)
        (le_ciSup (f := fun f : intermediate_field_matrix_condition_8.Z.coordinate_value_finset W t e b => v (φ.val f)) (Finite.bddAbove_range _)
          ⟨f₀, hf₀⟩)
    have hs0 := intermediate_field_matrix_condition_8.marked_weight_ne_zero hs log_height_le_of_size_bound hB add_le_of_power_bounds
    have hσ : 0 < v (aeval (fun l => z l / z o) (specialise_1 θ qs)) :=
      v.pos (intermediate_field_matrix_condition_8.normalized_aeval_ne_zero hs log_height_le_of_size_bound)
    have hxK : quot add_le_of_power_bounds f₀ I₁ * intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient add_le_of_power_bounds) * f₀ ^ N = intermediate_field_matrix_condition_8.Z.row_100 W I₁ ^ N := by
      simp only [quot]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ eq_zero_of_rat_mul_integral)]
    have h_le_8669 := h_loc_14065.2.1 _ (h_loc_23575 add_le_of_power_bounds ⟨f₀, hf₀⟩ I₁ eq_zero_of_rat_mul_integral)
    have h_loc_6120 := h_loc_14065.2.1 _ (h_loc_15476 add_le_of_power_bounds hf₀)
    have h_ne_zero_553 := h_loc_14065.2.1 _ (h_loc_15476 add_le_of_power_bounds (h_loc_8800 b I₁))
    have intermediate_field_valuation_condition_holds_3 := h_loc_16884 (marked_index_space.exists_etale_principal_quotient add_le_of_power_bounds)
    have h_loc_14617 : φ.val (quot add_le_of_power_bounds f₀ I₁) * φ.val (intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient add_le_of_power_bounds)) * φ.val f₀ ^ N =
        φ.val (intermediate_field_matrix_condition_8.Z.row_100 W I₁) ^ N := by
      rw [← φ.valuation_bound_of_curve_expansion h_loc_6120, ← φ.residue_congr_mul h_le_8669 intermediate_field_valuation_condition_holds_3.1,
        ← φ.residue_congr_mul (φ.A.mul_mem h_le_8669 intermediate_field_valuation_condition_holds_3.1) (pow_mem h_loc_6120 N), hxK, φ.valuation_bound_of_curve_expansion h_ne_zero_553]
    have h_ne_zero_31 : marked_coordinates (B := B) θ qs e z o (marked_index_space.exists_etale_principal_quotient add_le_of_power_bounds) =
        aeval (fun l => z l / z o) (specialise_1 θ qs) / (z b / z o) ^ e := rfl
    rw [intermediate_field_valuation_condition_holds_3.2, h_ne_zero_31] at h_loc_14617
    have hrel := congrArg v h_loc_14617
    simp only [map_mul] at hrel
    rw [map_div₀ v (aeval (fun l => z l / z o) (specialise_1 θ qs)) ((z b / z o) ^ e)] at hrel
    simp only [map_pow] at hrel
    have hQ : v (φ.val (quot add_le_of_power_bounds f₀ I₁)) ≤ (if IsNonarchimedean v then 1 else (G^[8] intermediate_field_matrix_condition_8.m : ℝ)) *
        max 1 (⨆ c : S, v (algebraMap k F c)) := by
      split_ifs with hna
      · rw [one_mul]
        exact noe_100.2 hna
      · exact noe_100.1
    rw [h_loc_4518, h_loc_24196, h_loc_4271]
    exact log_product_le_of_power_comparison hX hY hσ prime_measure_eq_1 hrel hQ

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
