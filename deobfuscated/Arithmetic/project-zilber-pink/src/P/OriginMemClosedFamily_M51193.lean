module

public import P.DenseRationalPlaceSystemCondition_M08952
import P.LieRepresentationOfAdjointGeneration_M35296
import P.ExistsBoundedLocalIdealExpansion_M57948
import P.MaskedCoefficientBot_M86432
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
namespace com_125
open Ari_102 MetricCone

namespace Closed_1
variable {T : Ari_102.Closed_1}

theorem shift_inf_ring_eq {U : T.Sub Unit} (hU : T.PrincipalPartBasis U) {t : ℝ} (ht : 0 ≤ t) : T.exists_uniform_valuation_bound_of_is_algebraic (-t) U ⊓ T.o = U := by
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

theorem origin_mem_closed_family : T.o ∈ T.C Unit := by
  simpa [Ari_102.Closed_1.pow_unit_1] using (Ari_102.Closed_1.origin_mem_unit_cone_1 (T := T) (ι := Unit))

theorem principal_part_inf_bound {S U n : T.Sub Unit} (hS : T.PrincipalPartBasis S) (hU : T.PrincipalPartBasis U) (hn : n ∈ T.C Unit) {b N : ℝ}
    (h_le_3292 : b ≤ N) (height_linear_forms_le : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (1 - b) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-N) U) :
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

theorem height_linear_forms_estimate {S n : T.Sub Unit} (hS : T.PrincipalPartBasis S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n) {N : ℕ}
    {U : ℕ → T.Sub Unit} (hU : ∀ b, T.PrincipalPartBasis (U b))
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
    have hle : T.exists_uniform_valuation_bound_of_is_algebraic ((m + 1 : ℕ) : ℝ) (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-((m + 1 : ℕ) : ℝ)) S) ≤ T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U (m + 1)) :=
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

theorem principal_part_basis_estimate {S n : T.Sub Unit} (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) {N : ℕ}
    (hnN : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.PrincipalPartBasis (U b))
    (height_linear_forms_le : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (1 - (b : ℝ)) T.o ⊔ T.exists_uniform_valuation_bound_of_is_algebraic (-(N : ℝ)) (U b)) :
    T.relative_subobject_weight S n ≤ ∑ b ∈ Finset.Icc 1 N, T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U b)) := by
  rw [Ari_102.Closed_1.relative_weight_of_level_bound hS hn hnN, Ari_102.Closed_1.pow_unit_1, Ari_102.Closed_1.exists_common_coordinate_indexing]
  have hch := height_linear_forms_estimate hS (T.matrix_card_le Unit hn) hon hU height_linear_forms_le N le_rfl
  have hnn : ∀ b, 0 ≤ T.exi_111 (T.exists_group_factorization 1 S ⊓ T.exists_group_factorization 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(N : ℝ)) S))]

end Closed_1

section Arith
variable {A : DenseRationalPlaceSystem}

theorem origin_le_filtration_point (P : Nat.Primes) {z : A.M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {R : ℕ} (hR : Mri_100.BoundedFiltration z R) :
    (A.pl P).T.o ≤ ((A.pl P).filtration_point (z.represents_ultralimit_scalar_action R)).pt.1 ∧
    ((A.pl P).filtration_point (z.represents_ultralimit_scalar_action R)).pt.1 ≤ (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-((2 * R : ℕ) : ℝ)) (A.pl P).T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * R → ((A.pl P).filtration_point (z.represents_ultralimit_scalar_action R)).pt.1 ≤
      (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (1 - (b : ℝ)) (A.pl P).T.o ⊔
        (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-((2 * R : ℕ) : ℝ)) (A.disjoint_average_norm_dist_bounds P ((z.represents_ultralimit_scalar_action R).step b)) := by
  have h_loc_4813 : (A.pl P).T.o ∈ (A.pl P).T.C Unit := Closed_1.origin_mem_closed_family
  have hfin : (Set.range (z.represents_ultralimit_scalar_action R).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - R, by simp⟩
  have h_loc_5499 := (A.pl P).finite_range_condition (z.represents_ultralimit_scalar_action R) hfin
  have h_mem_1603 : ∀ S, (A.pl P).disjoint_average_norm_dist_bounds S ∈ (A.pl P).T.C Unit := fun S => ((A.pl P).pure S).1
  have h_le_6120 : ∀ S, (A.pl P).disjoint_average_norm_dist_bounds S ≤ (A.pl P).T.o := fun S => by
    simpa [Ari_102.Closed_1.pow_unit_1] using ((A.pl P).pure S).2.1
  have h_loc_15932 : ∀ β S, (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-β) ((A.pl P).disjoint_average_norm_dist_bounds S) ≤ (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-β) (A.pl P).T.o := fun β S =>
    (Ari_102.Closed_1.transform_le_transform_iff _ (h_mem_1603 S) h_loc_4813).2 (h_le_6120 S)
  have h_loc_15676 : ∀ β : ℝ, ((2 * R : ℕ) : ℝ) < β → (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-β) ((A.pl P).disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action R).step β)) = ⊥ := by
    intro β hβ
    have : (z.represents_ultralimit_scalar_action R).step β = ⊥ := by
      simp only [Mri_100.shift_step]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, (A.pl P).local_image_bot, Ari_102.Closed_1.transform_bot_1]
  refine ⟨?_, ?_, ?_⟩
  · apply h_loc_5499.1
    refine ⟨0, ?_⟩
    have : (z.represents_ultralimit_scalar_action R).step 0 = ⊤ := by
      simp only [Mri_100.shift_step, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, (A.pl P).image_top_eq_power, neg_zero]
    exact Ari_102.Closed_1.zero_stage_eq_self h_loc_4813
  · apply h_loc_5499.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [h_loc_15676 β hβ]; exact bot_le
    · push_neg at hβ
      exact (h_loc_15932 β _).trans (Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_loc_4813)
  · intro b hb1 hb2
    rw [DenseRationalPlaceSystem.pointwise_eq]
    have h_ne_zero_1173 := h_mem_1603 ((z.represents_ultralimit_scalar_action R).step b)
    apply h_loc_5499.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [h_loc_15676 β hβ]; exact bot_le
    · push_neg at hβ
      by_cases h_loc_12144 : β ≤ (b : ℝ) - 1
      · exact ((h_loc_15932 β _).trans (Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_loc_4813)).trans le_sup_left
      · push_neg at h_loc_12144
        refine le_sup_of_le_right ?_
        have exists_square_parameter_configuration : (z.represents_ultralimit_scalar_action R).step β ≤ (z.represents_ultralimit_scalar_action R).step b := by
          simp only [Mri_100.shift_step]
          rw [hzi (β - R)]
          apply z.anti
          have : ((b : ℤ) - R) ≤ ⌈β - R⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-β) ((A.pl P).disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action R).step β))
            ≤ (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-β) ((A.pl P).disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action R).step b)) :=
              (Ari_102.Closed_1.transform_le_transform_iff _ (h_mem_1603 _) h_ne_zero_1173).2 ((A.pl P).disjoint_average_norm_dist_bounds.monotone exists_square_parameter_configuration)
          _ ≤ (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-((2 * R : ℕ) : ℝ)) ((A.pl P).disjoint_average_norm_dist_bounds ((z.represents_ultralimit_scalar_action R).step b)) :=
              Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) h_ne_zero_1173

theorem sum_icc_eq_sum_range_reverse (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem local_subspace_mass_bound (hW : dense_rational_place_system_condition_1 A) (P : Nat.Primes) (S : A.M.Sub Unit) {z : A.M.F}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    A.local_subspace_mass P S ((A.pl P).exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A.red P S)) (A.map_105 P z).exists_maximal_ideal_of_valuation := by
  obtain ⟨local_pair_relation, hlo_118⟩ := Mri_100.exists_bound_of_finite_step_range hz
  set R : ℕ := ⌈(local_pair_relation : ℝ)⌉₊ with h_loc_18331
  have h_loc_4634 : (local_pair_relation : ℝ) ≤ R := Nat.le_ceil _
  have hR : Mri_100.BoundedFiltration z R := ⟨fun a ha => hlo_118.low a (by linarith), fun a ha => hlo_118.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := origin_le_filtration_point P hz hzi hR
  have hpure := A.prime_congruence_1 P S
  have h_loc_9143 := Closed_1.principal_part_basis_estimate hpure.1 ((A.pl P).filtration_point (z.represents_ultralimit_scalar_action R)).pt.2 h1 h2
    (U := fun b => A.disjoint_average_norm_dist_bounds P ((z.represents_ultralimit_scalar_action R).step b)) (fun b => (A.prime_congruence_1 P _).1) h3
  simp only [hW P S] at h_loc_9143
  have hnz := ((A.pl P).filtration_point z).pt.2
  have e2 : ((A.pl P).exists_fixed_tripotent_of_idempotent z).pt.1 = (A.pl P).T.exists_uniform_valuation_bound_of_is_algebraic (-(-z.mul_volume_ball_le_lintegral_of_circle_average)) ((A.pl P).filtration_point z).pt.1 := by
    rw [neg_neg]; exact (A.pl P).filtration_point_bound z
  have blm_100 := Ari_102.Closed_1.relative_weight_shift hpure.1 hnz (-z.mul_volume_ball_le_lintegral_of_circle_average)
  have def_100 := Ari_102.Closed_1.relative_weight_shift hpure.1 hnz (R : ℝ)
  rw [(A.pl P).filtration_point_scalar_action z R, def_100] at h_loc_9143
  have computability_principle_3 : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (Fin_101.eq_of_le_of_rank_ge bot_le (by rw [A.eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero])).symm
  have hIS : weighted_atlas_transform.IntegrableFunctions_8.filtration_integrability (A.map_105 P z) := by
    intro a; rw [DenseRationalPlaceSystem.map_to_residue_field_step, DenseRationalPlaceSystem.map_to_residue_field_step, hzi a]
  have h_le_1608 : Mri_100.BoundedFiltration (A.map_105 P z) R :=
    ⟨fun a ha => by rw [DenseRationalPlaceSystem.map_to_residue_field_step, hR.low a ha, A.reduction_top P],
     fun a ha => by rw [DenseRationalPlaceSystem.map_to_residue_field_step, hR.high a ha, computability_principle_3]⟩
  have hip := weighted_atlas_transform.IntegrableFunctions_8.filtration_integrability.bilinear_form_add_eq_sum hIS h_le_1608 (A.red P S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * R), Fin_101.eta_100 (M := (A.res P).M)
      (A.red P S ⊓ A.red P ((z.represents_ultralimit_scalar_action R).step b)) =
      ∑ i ∈ Finset.range (2 * R), val (A.red P S ⊓ (A.map_105 P z).step (R - i)) := by
    rw [sum_icc_eq_sum_range_reverse]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * R := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * R - i : ℕ) : ℝ) - R = R - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [Fin_101.val_eq_ratio_multiplier, DenseRationalPlaceSystem.map_to_residue_field_step, Mri_100.shift_step, hc]
  have h_loc_21451 : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A.red P S)) (A.map_105 P z).exists_maximal_ideal_of_valuation =
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A.red P S)) (A.map_105 P z) + (-(A.map_105 P z).mul_volume_ball_le_lintegral_of_circle_average) * (Mri_100.algebraic_independent_of_adjoin_eq_top (A.red P S)).mul_volume_ball_le_lintegral_of_circle_average :=
    Mri_100.pairing_translate_right _ _ _
  have com_102 : val (A.red P S) = Fin_101.eta_100 S := by rw [Fin_101.val_eq_ratio_multiplier, A.eventually_exists_bounded_ratio_multiplier_1]
  rw [Mri_100.residual_total_eq_val, com_102, DenseRationalPlaceSystem.residue_map_preserves_invariants] at h_loc_21451
  have h_loc_17450 : A.local_subspace_mass P S ((A.pl P).exists_fixed_tripotent_of_idempotent z) =
      (A.pl P).T.relative_subobject_weight (A.disjoint_average_norm_dist_bounds P S) ((A.pl P).filtration_point z).pt.1 + -z.mul_volume_ball_le_lintegral_of_circle_average * (A.pl P).T.exi_111 (A.disjoint_average_norm_dist_bounds P S) := by
    rw [← blm_100, ← e2]; rfl
  rw [h_loc_17450, h_loc_21451, hpure.2]
  rw [hpure.2] at h_loc_9143
  rw [com_102] at hip
  linarith

theorem residue_pairing_lower_bound (hW : dense_rational_place_system_condition_1 A) (P : Nat.Primes) {y z : A.M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    (A.pl P).b y ((A.pl P).exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z).exists_maximal_ideal_of_valuation := by
  have form_nonneg_of_mem : (A.pl P).compact_chart_density_gluing ((A.pl P).exists_fixed_tripotent_of_idempotent z) = 0 := ((A.pl P).filtration_projection_properties z z).2.1
  rw [DenseRationalPlaceSystem.eq_step_integral_of_vanishing P hy form_nonneg_of_mem]
  obtain ⟨local_pair_relation, hlo_118⟩ := Mri_100.exists_bound_of_finite_step_range hy
  have hR : (0 : ℝ) ≤ local_pair_relation := local_pair_relation.2
  have hei_109 : (A.map_105 P y).step (-(local_pair_relation : ℝ)) = ⊤ := by
    rw [DenseRationalPlaceSystem.map_to_residue_field_step, hlo_118.low _ le_rfl, A.reduction_top P]
  have computability_principle_3 : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (Fin_101.eq_of_le_of_rank_ge bot_le (by rw [A.eventually_exists_bounded_ratio_multiplier_1, Fin_101.bottom_weight_eq_zero, Fin_101.bottom_weight_eq_zero])).symm
  have h_loc_13721 : ∀ a > (local_pair_relation : ℝ), (A.map_105 P y).step a = ⊥ := fun a ha => by
    rw [DenseRationalPlaceSystem.map_to_residue_field_step, hlo_118.high a ha, computability_principle_3]
  have h_loc_16964 : paired_integrals_eq_diagonal ((A.res P).M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact (A.res P).mass
  rw [Mri_100.pairing_eq_integral_add_boundary hR hei_109 h_loc_13721, Mri_100.filtration_invariant_eq_zero h_loc_16964, mul_zero, zero_add]
  have house_zero_2 : ∀ a ∉ Set.Ioc (-(local_pair_relation : ℝ)) local_pair_relation, A.local_subspace_mass P (y.step a) ((A.pl P).exists_fixed_tripotent_of_idempotent z) = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [hlo_118.low a ha]; exact DenseRationalPlaceSystem.top_coeff_eq_zero_of_density_eq_zero P form_nonneg_of_mem
    · rw [hlo_118.high a ha]; exact DenseRationalPlaceSystem.masked_coefficient_bot P _
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero house_zero_2,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => A.local_subspace_mass P (y.step a) ((A.pl P).exists_fixed_tripotent_of_idempotent z) :=
    Mri_100.integrable_comp_step_1 hy (fun S => A.local_subspace_mass P S ((A.pl P).exists_fixed_tripotent_of_idempotent z)) (DenseRationalPlaceSystem.masked_coefficient_bot P _) (DenseRationalPlaceSystem.top_coeff_eq_zero_of_density_eq_zero P form_nonneg_of_mem)
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (Mri_100.interval_integrable_step_pairing (A.map_105 P y) _ _ _) (fun a _ => ?_)
  rw [DenseRationalPlaceSystem.map_to_residue_field_step]
  exact local_subspace_mass_bound hW P _ hz hzi

theorem dense_place_measure_of_prime_condition {A : DenseRationalPlaceSystem} (h : dense_rational_place_system_condition_1 A) : dense_place_measure_condition A := by
  intro P y z hz hzi
  have form_nonneg_of_mem : (A.pl P).compact_chart_density_gluing ((A.pl P).exists_fixed_tripotent_of_idempotent z) = 0 := ((A.pl P).filtration_projection_properties z z).2.1
  have h_loc_16964 : paired_integrals_eq_diagonal ((A.res P).M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact (A.res P).mass
  have h_le_8298 : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := PrimeLocalAnalysis.paired_integrals_unit A
  have hf : Continuous fun y : A.M.F => (A.pl P).b y ((A.pl P).exists_fixed_tripotent_of_idempotent z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist ((A.pl P).exists_fixed_tripotent_of_idempotent z) ProjectiveKobayashiChain.o))
      fun y y' => ?_).continuous
    have h4 := ((A.pl P).filtration_projection_properties y y').2.2.2.2 _ ProjectiveKobayashiChain.o form_nonneg_of_mem (A.pl P).map_origin_eq_zero
    rw [(A.pl P).base_value_eq_zero, (A.pl P).base_value_eq_zero, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (Mri_100.dist_normalize_le_of_zero h_le_8298 y y') dist_nonneg)
  have hg : Continuous fun y : A.M.F => matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation := by
    have hc : Continuous fun y : A.M.F => (A.map_105 P y).exists_maximal_ideal_of_valuation :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (Mri_100.dist_normalize_le_of_zero h_loc_16964 _ _).trans (PrimeLocalAnalysis.dist_map_to_residue_field_le P y y')).continuous
    unfold MetricCone.matrix_family_bilinear_form MetricCone.isi_100
    fun_prop
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {y : A.M.F | (A.pl P).b y ((A.pl P).exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation} :=
    isClosed_le hf hg
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | (A.pl P).b y ((A.pl P).exists_fixed_tripotent_of_idempotent z) ≤ matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation} := by
    intro y hy
    have e : matrix_family_bilinear_form (A.map_105 P y).exists_maximal_ideal_of_valuation (A.map_105 P z).exists_maximal_ideal_of_valuation = matrix_family_bilinear_form (A.map_105 P y) (A.map_105 P z).exists_maximal_ideal_of_valuation := by
      rw [Mri_100.bilinear_form_centered h_loc_16964]
      have := Mri_100.pairing_translate_right (A.map_105 P y) (A.map_105 P z) (-(A.map_105 P z).mul_volume_ball_le_lintegral_of_circle_average)
      change _ = matrix_family_bilinear_form (A.map_105 P y) ((A.map_105 P z).represents_ultralimit_scalar_action (-(A.map_105 P z).mul_volume_ball_le_lintegral_of_circle_average))
      rw [this]; ring
    simp only [Set.mem_setOf_eq, e]
    exact residue_pairing_lower_bound h P hy hz hzi
  have hd : closure {y : A.M.F | (Set.range y.step).Finite} = Set.univ := Mri_100.dense_finite_range_steps.closure_eq
  exact nonvanishing_on_closed_ball_of_frequently.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end Arith

end com_125
