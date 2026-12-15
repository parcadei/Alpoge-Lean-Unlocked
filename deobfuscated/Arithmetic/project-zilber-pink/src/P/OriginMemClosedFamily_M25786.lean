module
public import P.ExistsAlgClosedValuationExtension_M10891
public import P.BoundedFiltration_M26432
import P.BoundedRatioMultiplierEq_M94261
import P.ResidueMapPreservesInvariants_M93060
import P.LieRepresentationOfAdjointGeneration_M35296
import P.ExistsBoundedLocalIdealExpansion_M57948
import P.MaskedCoefficientBot_M86432
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387

@[expose] public section

noncomputable section
namespace com_125.Field.PrimeIdealModel
open Ari_102 MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}

theorem shift_inf_ring_eq {T : Ari_102.Closed_1} {U : T.Sub Unit} (hU : T.PrincipalPartBasis U) {t : ℝ} (ht : 0 ≤ t) :
    T.exists_uniform_valuation_bound_of_is_algebraic (-t) U ⊓ T.o = U := by
  have h_loc_4813 : T.o ∈ T.C Unit := by simpa [Ari_102.Closed_1.pow_unit_1] using (Ari_102.Closed_1.origin_mem_unit_cone_1 (T := T) (ι := Unit))
  have h1 : T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.exists_uniform_valuation_bound_of_is_algebraic t T.o) = T.o := by
    rw [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813, neg_add_cancel, Ari_102.Closed_1.zero_stage_eq_self h_loc_4813]
  have h2 : T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.exists_uniform_valuation_bound_of_is_algebraic t U) = U := by
    rw [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hU.1, neg_add_cancel, Ari_102.Closed_1.zero_stage_eq_self hU.1]
  have hp : U ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t T.o = T.exists_uniform_valuation_bound_of_is_algebraic t U := by
    simpa [Ari_102.Closed_1.pow_unit_1] using hU.2.2 t ht
  calc T.exists_uniform_valuation_bound_of_is_algebraic (-t) U ⊓ T.o = T.exists_uniform_valuation_bound_of_is_algebraic (-t) U ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-t) (T.exists_uniform_valuation_bound_of_is_algebraic t T.o) := by rw [h1]
    _ = T.exists_uniform_valuation_bound_of_is_algebraic (-t) (U ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t T.o) := (Ari_102.Closed_1.shift_inf _ hU.1 (T.iterate_mem_ratio_closure t _ h_loc_4813)).symm
    _ = U := by rw [hp, h2]

theorem origin_mem_closed_family {T : Ari_102.Closed_1} : T.o ∈ T.C Unit := by
  simpa [Ari_102.Closed_1.pow_unit_1] using (Ari_102.Closed_1.origin_mem_unit_cone_1 (T := T) (ι := Unit))

theorem principal_part_inf_bound {T : Ari_102.Closed_1} {S U n : T.Sub Unit} (hS : T.PrincipalPartBasis S) (hU : T.PrincipalPartBasis U) (hn : n ∈ T.C Unit)
    {b N : ℝ} (h_le_3292 : b ≤ N) (height_linear_forms_le : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (1 - b) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-N) U) :
    T.exists_uniform_valuation_bound_of_is_algebraic b (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-b) S) ≤ S ⊓ T.exists_group_factorization 1 U := by
  have h_loc_4813 := origin_mem_closed_family (T := T)
  have hSo : S ≤ T.o := by simpa [Ari_102.Closed_1.pow_unit_1] using hS.2.1
  have hmem : T.exists_uniform_valuation_bound_of_is_algebraic (1 - b) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-N) U ∈ T.C Unit :=
    (T.C Unit).sup_mem (T.iterate_mem_ratio_closure _ _ h_loc_4813) (T.iterate_mem_ratio_closure _ _ hU.1)
  have e1 : T.exists_uniform_valuation_bound_of_is_algebraic b (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-b) S) = T.exists_uniform_valuation_bound_of_is_algebraic b n ⊓ S := by
    rw [Ari_102.Closed_1.shift_inf _ hn (T.iterate_mem_ratio_closure _ _ hS.1), ← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hS.1, add_neg_cancel,
      Ari_102.Closed_1.zero_stage_eq_self hS.1]
  have e2 : T.exists_uniform_valuation_bound_of_is_algebraic b (T.exists_uniform_valuation_bound_of_is_algebraic (1 - b) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-N) U) = T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-(N - b)) U := by
    rw [Ari_102.Closed_1.transform_sup _ (T.iterate_mem_ratio_closure _ _ h_loc_4813) (T.iterate_mem_ratio_closure _ _ hU.1), ← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813,
      ← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hU.1]
    congr 2 <;> ring
  have h1 : T.exists_uniform_valuation_bound_of_is_algebraic b n ≤ T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-(N - b)) U := by
    rw [← e2]; exact (Ari_102.Closed_1.transform_le_transform_iff b hn hmem).2 height_linear_forms_le
  have h2 : (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-(N - b)) U) ⊓ T.o = T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ U := by
    rw [sup_inf_assoc_of_le _ (T.ackermann_iterate_bound 1 zero_le_one _ h_loc_4813), shift_inf_ring_eq hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.exists_uniform_valuation_bound_of_is_algebraic b n ⊓ S ≤ (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o ⊔ U := h2
    _ = T.exists_group_factorization 1 U := by simp [Ari_102.Closed_1.exists_group_factorization, Ari_102.Closed_1.pow_unit_1, sup_comm]

theorem height_linear_forms_estimate {T : Ari_102.Closed_1} {S n : T.Sub Unit} (hS : T.PrincipalPartBasis S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n)
    {N : ℕ} {U : ℕ → T.Sub Unit} (hU : ∀ b, T.PrincipalPartBasis (U b))
    (height_linear_forms_le : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (1 - (b : ℝ)) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U b))) := by
  have h_loc_4813 := origin_mem_closed_family (T := T)
  have hSo : S ≤ T.o := by simpa [Ari_102.Closed_1.pow_unit_1] using hS.2.1
  intro m
  induction m with
  | zero =>
    intro _
    have : n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((0 : ℕ) : ℝ)) S = S := by
      rw [Nat.cast_zero, neg_zero, Ari_102.Closed_1.zero_stage_eq_self hS.1]; exact inf_eq_right.2 (hSo.trans hon)
    rw [this, RelativeSubmoduleMeasure.rel_self]; exact bot_le
  | succ m ih =>
    intro hm
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have a1 : T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S :=
      Ari_102.Closed_1.span_power_bound_antitone_1 (by push_cast; linarith) hS.1
    have a2 : T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) T.o = T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) S := by
      have : T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S = T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) (T.exists_uniform_valuation_bound_of_is_algebraic (-1) S) := by
        rw [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hS.1]; congr 1; push_cast; ring
      rw [this, ← Ari_102.Closed_1.shift_inf _ (T.iterate_mem_ratio_closure _ _ hS.1) h_loc_4813, shift_inf_ring_eq hS zero_le_one]
    have h_loc_14297 : (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) S) =
        (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.iterate_mem_ratio_closure _ _ hS.1)
    have hle : T.exists_uniform_valuation_bound_of_is_algebraic ((m + 1 : ℕ) : ℝ) (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S) ≤
        T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U (m + 1)) :=
      (principal_part_inf_bound hS (hU _) hn (by exact_mod_cast hm) (height_linear_forms_le (m + 1) (by omega) hm)).trans
        (inf_le_inf_right _ (by simp only [Ari_102.Closed_1.exists_group_factorization]; exact le_sup_left))
    have hwo : T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U (m + 1)) ≤ T.o.pow Unit := by
      rw [Ari_102.Closed_1.pow_unit_1]
      exact inf_le_left.trans (sup_le hSo (by simpa [Ari_102.Closed_1.pow_unit_1] using T.ackermann_iterate_bound 1 zero_le_one _ h_loc_4813))
    have hfin := Ari_102.valuation_descent.rel_pow_ne_top hwo zero_le_one
    have exists_square_parameter_configuration : T.rel (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) S) ≤
        ENNReal.ofReal (T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U (m + 1)))) := by
      rw [RelativeSubmoduleMeasure.rel_eq_of_inf_eq _ h_loc_14297, ← Ari_102.Closed_1.rel_transform_eq ((m + 1 : ℕ) : ℝ) hXC (T.iterate_mem_ratio_closure _ _ h_loc_4813),
        ← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813]
      have e : ((m + 1 : ℕ) : ℝ) + -(m : ℝ) = 1 := by push_cast; ring
      rw [e, Ari_102.Closed_1.exi_111, ENNReal.ofReal_toReal hfin]
      simpa [Ari_102.Closed_1.pow_unit_1] using RelativeSubmoduleMeasure.rel_monotone_left _ hle (T.exists_uniform_valuation_bound_of_is_algebraic 1 T.o)
    calc T.rel (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S) S
        ≤ T.rel (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) S) +
            T.rel (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(m : ℝ)) S) S := RelativeSubmoduleMeasure.rel_triangle_1 _ _ _ _
      _ ≤ ENNReal.ofReal (T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U (m + 1)))) +
            ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U b))) :=
          add_le_add exists_square_parameter_configuration (ih hmN)
      _ = ∑ b ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U b))) := by
          rw [Finset.sum_Icc_succ_top (by omega), add_comm]

theorem principal_part_basis_estimate {T : Ari_102.Closed_1} {S n : T.Sub Unit} (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    {N : ℕ} (hnN : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.PrincipalPartBasis (U b))
    (height_linear_forms_le : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (1 - (b : ℝ)) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-(N : ℝ)) (U b)) :
    T.relative_subobject_weight S n ≤ ∑ b ∈ Finset.Icc 1 N, T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U b)) := by
  rw [Ari_102.Closed_1.relative_weight_of_level_bound hS hn hnN, Ari_102.Closed_1.pow_unit_1, Ari_102.Closed_1.exists_common_coordinate_indexing]
  have hch := height_linear_forms_estimate hS (T.matrix_card_le Unit hn) hon hU height_linear_forms_le N le_rfl
  have hnn : ∀ b, 0 ≤ T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(N : ℝ)) S))]

theorem origin_le_filtration_point_1 {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Ari_102.Place_1 𝔏) {z : Mri_100 𝔏}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {N : ℕ}
    (hR : Mri_100.BoundedFiltration z N) :
    v.T.o ≤ (v.filtration_point (z.represents_ultralimit_scalar_action N)).pt.1 ∧
    (v.filtration_point (z.represents_ultralimit_scalar_action N)).pt.1 ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-((2 * N : ℕ) : ℝ)) v.T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * N → (v.filtration_point (z.represents_ultralimit_scalar_action N)).pt.1 ≤
      v.T.exists_uniform_valuation_bound_of_is_algebraic (1 - (b : ℝ)) v.T.o ⊔ v.T.exists_uniform_valuation_bound_of_is_algebraic (-((2 * N : ℕ) : ℝ)) (v.disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action N).step b)) := by
  have h_loc_4813 : v.T.o ∈ v.T.C Unit := origin_mem_closed_family
  have hfin : (Set.range (z.represents_ultralimit_scalar_action N).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - N, by simp⟩
  have h_loc_5499 := v.finite_range_condition (z.represents_ultralimit_scalar_action N) hfin
  have h_mem_1603 : ∀ S, v.disjoint_average_norm_dist_bounds S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h_le_6120 : ∀ S, v.disjoint_average_norm_dist_bounds S ≤ v.T.o := fun S => by
    simpa [Ari_102.Closed_1.pow_unit_1] using (v.pure S).2.1
  have h_loc_15932 : ∀ β S, v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds S) ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) v.T.o := fun β S =>
    (Ari_102.Closed_1.transform_le_transform_iff _ (h_mem_1603 S) h_loc_4813).2 (h_le_6120 S)
  have h_loc_15676 : ∀ β : ℝ, ((2 * N : ℕ) : ℝ) < β → v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action N).step β)) = ⊥ := by
    intro β hβ
    have : (z.represents_ultralimit_scalar_action N).step β = ⊥ := by
      simp only [Mri_100.shift_step]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, v.local_image_bot, Ari_102.Closed_1.transform_bot_1]
  refine ⟨?_, ?_, ?_⟩
  · apply h_loc_5499.1
    refine ⟨0, ?_⟩
    have : (z.represents_ultralimit_scalar_action N).step 0 = ⊤ := by
      simp only [Mri_100.shift_step, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, v.image_top_eq_power, neg_zero]
    exact Ari_102.Closed_1.zero_stage_eq_self h_loc_4813
  · apply h_loc_5499.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [h_loc_15676 β hβ]; exact bot_le
    · push Not at hβ
      exact (h_loc_15932 β _).trans (Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_loc_4813)
  · intro b hb1 hb2
    have h_ne_zero_1173 := h_mem_1603 ((z.represents_ultralimit_scalar_action N).step b)
    apply h_loc_5499.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [h_loc_15676 β hβ]; exact bot_le
    · push Not at hβ
      by_cases h_loc_12144 : β ≤ (b : ℝ) - 1
      · exact ((h_loc_15932 β _).trans (Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_loc_4813)).trans le_sup_left
      · push Not at h_loc_12144
        refine le_sup_of_le_right ?_
        have exists_square_parameter_configuration : (z.represents_ultralimit_scalar_action N).step β ≤ (z.represents_ultralimit_scalar_action N).step b := by
          simp only [Mri_100.shift_step]
          rw [hzi (β - N)]
          apply z.anti
          have : ((b : ℤ) - N) ≤ ⌈β - N⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action N).step β))
            ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (v.disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action N).step b)) :=
              (Ari_102.Closed_1.transform_le_transform_iff _ (h_mem_1603 _) h_ne_zero_1173).2 (v.disjoint_average_norm_dist_bounds.monotone exists_square_parameter_configuration)
          _ ≤ v.T.exists_uniform_valuation_bound_of_is_algebraic (-((2 * N : ℕ) : ℝ)) (v.disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action N).step b)) :=
              Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_ne_zero_1173

theorem sum_icc_eq_sum_range_reverse (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at *; omega
  · intro i hi; simp only [Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem residue_pairing_estimate_1 (Z : GradedCoefficientSystem B ι R) (S : M.Sub Unit) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.T.relative_subobject_weight (B.disjoint_average_norm_dist_bounds S) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red S)) (Z.map_105 z).exists_maximal_ideal_of_valuation := by
  obtain ⟨local_pair_relation, hlo_118⟩ := Mri_100.exists_bound_of_finite_step_range hz
  set N : ℕ := ⌈(local_pair_relation : ℝ)⌉₊ with h_loc_22791
  have h_loc_4634 : (local_pair_relation : ℝ) ≤ N := Nat.le_ceil _
  have hR : Mri_100.BoundedFiltration z N := ⟨fun a ha => hlo_118.low a (by linarith), fun a ha => hlo_118.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := origin_le_filtration_point_1 B.exists_alg_closed_valuation_extension hz hzi hR
  have hpure := B.prime_congruence_1 S
  have h_loc_9143 := principal_part_basis_estimate hpure.1 (B.exists_alg_closed_valuation_extension.filtration_point (z.represents_ultralimit_scalar_action N)).pt.2 h1 h2
    (U := fun b => B.disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action N).step b)) (fun b => (B.prime_congruence_1 _).1) h3
  simp only [bounded_ratio_multiplier_eq Z] at h_loc_9143
  have hnz : (B.exists_alg_closed_valuation_extension.filtration_point z).pt.1 ∈ B.T.L Unit := (B.exists_alg_closed_valuation_extension.filtration_point z).pt.2
  have e2 : (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 = B.T.exists_uniform_valuation_bound_of_is_algebraic (-(-z.mul_volume_ball_le_lintegral_of_circle_average)) (B.exists_alg_closed_valuation_extension.filtration_point z).pt.1 := by
    rw [neg_neg]; exact B.exists_alg_closed_valuation_extension.filtration_point_bound z
  have hna : (B.exists_alg_closed_valuation_extension.filtration_point (z.represents_ultralimit_scalar_action N)).pt.1 = B.T.exists_uniform_valuation_bound_of_is_algebraic (-(N : ℝ)) (B.exists_alg_closed_valuation_extension.filtration_point z).pt.1 :=
    B.exists_alg_closed_valuation_extension.filtration_point_scalar_action z N
  have blm_100 := Ari_102.Closed_1.relative_weight_shift hpure.1 hnz (-z.mul_volume_ball_le_lintegral_of_circle_average)
  have def_100 := Ari_102.Closed_1.relative_weight_shift hpure.1 hnz (N : ℝ)
  rw [hna, def_100] at h_loc_9143
  have computability_principle_3 : Z.red (⊥ : M.Sub Unit) = ⊥ :=
    (Fin_101.eq_of_le_of_rank_ge bot_le (by rw [Z.eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero])).symm
  have hIS : weighted_atlas_transform.IntegrableFunctions_8.filtration_integrability (Z.map_105 z) := by
    intro a; rw [GradedCoefficientSystem.map_to_residue_field_step, GradedCoefficientSystem.map_to_residue_field_step, hzi a]
  have h_le_1608 : Mri_100.BoundedFiltration (Z.map_105 z) N :=
    ⟨fun a ha => by rw [GradedCoefficientSystem.map_to_residue_field_step, hR.low a ha, Z.red_top],
     fun a ha => by rw [GradedCoefficientSystem.map_to_residue_field_step, hR.high a ha, computability_principle_3]⟩
  have hip := weighted_atlas_transform.IntegrableFunctions_8.filtration_integrability.bilinear_form_add_eq_sum hIS h_le_1608 (Z.red S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * N), Fin_101.eta_100 (M := R)
      (Z.red S ⊓ Z.red ((z.represents_ultralimit_scalar_action N).step b)) =
      ∑ i ∈ Finset.range (2 * N), Ari_102.val (Z.red S ⊓ (Z.map_105 z).step (N - i)) := by
    rw [sum_icc_eq_sum_range_reverse]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * N := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * N - i : ℕ) : ℝ) - N = N - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [Fin_101.val_eq_ratio_multiplier, GradedCoefficientSystem.map_to_residue_field_step, Mri_100.shift_step, hc]
  have h_loc_21451 : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red S)) (Z.map_105 z).exists_maximal_ideal_of_valuation =
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red S)) (Z.map_105 z) + (-(Z.map_105 z).mul_volume_ball_le_lintegral_of_circle_average) * (Mri_100.algebraic_independent_of_adjoin_eq_top (Z.red S)).mul_volume_ball_le_lintegral_of_circle_average :=
    Mri_100.pairing_translate_right _ _ _
  have com_102 : Ari_102.val (Z.red S) = Fin_101.eta_100 S := by rw [Fin_101.val_eq_ratio_multiplier, Z.eventually_exists_bounded_ratio_multiplier_1]
  rw [Mri_100.residual_total_eq_val, com_102, (Z.residue_map_preserves_invariants z).1] at h_loc_21451
  have h_loc_17450 : B.T.relative_subobject_weight (B.disjoint_average_norm_dist_bounds S) (B.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent z).pt.1 =
      B.T.relative_subobject_weight (B.disjoint_average_norm_dist_bounds S) (B.exists_alg_closed_valuation_extension.filtration_point z).pt.1 + -z.mul_volume_ball_le_lintegral_of_circle_average * B.T.exi_111 (B.disjoint_average_norm_dist_bounds S) := by
    rw [e2]; exact blm_100
  rw [h_loc_17450, h_loc_21451, hpure.2]
  rw [hpure.2] at h_loc_9143
  rw [com_102] at hip
  linarith

end com_125.Field.PrimeIdealModel
