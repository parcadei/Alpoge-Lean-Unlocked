module
public import P.RealWeightKernel_M71284
public import P.FiniteFiberMapEqModification_M81457
public import P.ClassFiltrationApply_M63963

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {h_arg_10458 : Type} [Fintype h_arg_10458]

def projective_tuple_condition (cls : h_arg_10458 → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → h_arg_10458) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
def tuple_scalar_extension (cls : h_arg_10458 → OnePoint K) (scaled_pair_sum : h_arg_10458 → BoundedLieFiltration M) {k : ℕ} (x : Fin k → h_arg_10458) : scalar_extension_condition_1 p M :=
  linear_relation_space p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then scaled_pair_sum (x h.choose) else 0

variable {p}

open Classical in
theorem scaled_pair_sum_bound [Nonempty h_arg_10458] (cls : h_arg_10458 → OnePoint K) (scaled_pair_sum : h_arg_10458 → BoundedLieFiltration M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → scalar_extension_condition_1 p M → ℝ) {ℓ galois_coordinate_eq ε : ℝ} (outside_exceptional_primes : ∀ θ, isi_100 (scaled_pair_sum θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ galois_coordinate_eq * dist w w') (h_le_4752 : 0 ≤ galois_coordinate_eq) (hε : 0 ≤ ε)
    (hyp : ∀ w : scalar_extension_condition_1 p M, isi_100 w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then TranscendentalParameter.estimate_of_single_depth_weight (cls θ) (scaled_pair_sum θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → h_arg_10458, if projective_tuple_condition cls A x then isi_100 (tuple_scalar_extension p cls scaled_pair_sum x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → h_arg_10458, if projective_tuple_condition cls A x then
          (∑ j, Ψ (cls (x j)) (tuple_scalar_extension p cls scaled_pair_sum x)) - (tuple_scalar_extension p cls scaled_pair_sum x).coefficient_bound_of_algebraic_independence else 0) +
        k * (ε + ℓ ^ 2 + ℓ * galois_coordinate_eq) := by
  classical
  have hℓ : 0 ≤ ℓ := (matrix_norm_nonneg _).trans (outside_exceptional_primes (Classical.arbitrary h_arg_10458))
  have hc0 : 0 ≤ ℓ ^ 2 + ℓ * galois_coordinate_eq := by positivity
  set T : Fin k → (Fin k → h_arg_10458) → ℝ := fun j x =>
    TranscendentalParameter.estimate_of_single_depth_weight (cls (x j)) (scaled_pair_sum (x j)) (tuple_scalar_extension p cls scaled_pair_sum x) - Ψ (cls (x j)) (tuple_scalar_extension p cls scaled_pair_sum x) with hT
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x : Fin k → h_arg_10458, (if projective_tuple_condition cls A x then isi_100 (tuple_scalar_extension p cls scaled_pair_sum x) ^ 2 else 0) =
      (if projective_tuple_condition cls A x then (∑ j, Ψ (cls (x j)) (tuple_scalar_extension p cls scaled_pair_sum x)) - (tuple_scalar_extension p cls scaled_pair_sum x).coefficient_bound_of_algebraic_independence
        else 0) + ∑ j, (if projective_tuple_condition cls A x then T j x else 0) := by
    intro x
    by_cases hg : projective_tuple_condition cls A x
    · simp only [if_pos hg]
      have transformed_vector_eigenvalue : tuple_scalar_extension p cls scaled_pair_sum x = filtration_scalar_extension p cls scaled_pair_sum x := by
        unfold tuple_scalar_extension filtration_scalar_extension
        congr
        funext v
        unfold class_filtration
        congr
      have H : TranscendentalParameter.ExtremalGrowthParameter (Finset.univ.image (cls ∘ x)) (class_filtration cls scaled_pair_sum x) (filtration_scalar_extension p cls scaled_pair_sum x) :=
        transcendental_submodule_condition p (Finset.univ.image (cls ∘ x)) (class_filtration cls scaled_pair_sum x)
      rw [← transformed_vector_eigenvalue] at H
      have hs : ∑ v ∈ Finset.univ.image (cls ∘ x), TranscendentalParameter.estimate_of_single_depth_weight v (class_filtration cls scaled_pair_sum x v) (tuple_scalar_extension p cls scaled_pair_sum x) =
          ∑ i, TranscendentalParameter.estimate_of_single_depth_weight (cls (x i)) (scaled_pair_sum (x i)) (tuple_scalar_extension p cls scaled_pair_sum x) :=
        sum_image_class_filtration scaled_pair_sum hg.1 (fun v z => TranscendentalParameter.estimate_of_single_depth_weight v z (tuple_scalar_extension p cls scaled_pair_sum x))
      have e1 : isi_100 (tuple_scalar_extension p cls scaled_pair_sum x) ^ 2 =
          (∑ i, TranscendentalParameter.estimate_of_single_depth_weight (cls (x i)) (scaled_pair_sum (x i)) (tuple_scalar_extension p cls scaled_pair_sum x)) - (tuple_scalar_extension p cls scaled_pair_sum x).coefficient_bound_of_algebraic_independence := by
        rw [← H.eq]
        unfold TranscendentalParameter.PolynomialGrowthFiltration
        rw [hs]
      rw [e1]
      simp only [hT]
      rw [Finset.sum_sub_distrib]
      ring
    · simp [if_neg hg]
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → h_arg_10458, if projective_tuple_condition cls A x then T j x else 0) ≤
      ε + (ℓ ^ 2 + ℓ * galois_coordinate_eq) := by
    intro j
    rw [← expect_update_eq_expect j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans
      (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
    set y : {i // i ≠ j} → h_arg_10458 := fun i => x i with hy
    set w := filtration_scalar_extension p cls scaled_pair_sum y with hw
    set is_admissible_selector : Prop := Function.Injective (cls ∘ y) ∧ ∀ i, cls (y i) ∈ A with h_loc_3028
    set A' : Set (OnePoint K) := if is_admissible_selector then A \ Set.range (cls ∘ y) else ∅ with hA'
    have h_le_2572 : A' ⊆ A := by
      simp only [hA']
      split_ifs
      · exact Set.diff_subset
      · exact Set.empty_subset _
    have h_mem_588 : ∀ θ, (fun i : {i // i ≠ j} => Function.update x j θ i) = y :=
      fun θ => funext fun i => Function.update_of_ne i.2 _ _
    have hlo_168 : ∀ θ, projective_tuple_condition cls A (Function.update x j θ) ↔ cls θ ∈ A' := by
      intro θ
      constructor
      · rintro ⟨hinj, combine_arithmetic_bounds⟩
        have hG : is_admissible_selector := by
          refine ⟨fun a b hab => Subtype.ext (@hinj a b ?_), fun i => ?_⟩
          · simpa [hy, Function.comp, Function.update_of_ne a.2, Function.update_of_ne b.2] using hab
          · simpa [hy, Function.update_of_ne i.2] using combine_arithmetic_bounds i
        simp only [hA', if_pos hG]
        refine ⟨by simpa using combine_arithmetic_bounds j, ?_⟩
        rintro ⟨i, hi⟩
        apply i.2
        apply hinj
        simpa [hy, Function.comp, Function.update_of_ne i.2] using hi
      · intro hθ
        by_cases hG : is_admissible_selector
        · simp only [hA', if_pos hG] at hθ
          obtain ⟨h_loc_5377, h_lt_798⟩ := hθ
          obtain ⟨hinj, combine_arithmetic_bounds⟩ := hG
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · by_cases ha : a = j <;> by_cases hb : b = j
            · rw [ha, hb]
            · exfalso
              apply h_lt_798
              refine ⟨⟨b, hb⟩, ?_⟩
              subst ha
              simpa [hy, Function.comp, Function.update_of_ne hb] using hab.symm
            · exfalso
              apply h_lt_798
              refine ⟨⟨a, ha⟩, ?_⟩
              subst hb
              simpa [hy, Function.comp, Function.update_of_ne ha] using hab
            · have := @hinj ⟨a, ha⟩ ⟨b, hb⟩
                (by simpa [hy, Function.comp, Function.update_of_ne ha, Function.update_of_ne hb] using hab)
              exact congrArg Subtype.val this
          · by_cases hi : i = j
            · subst hi
              simpa using h_loc_5377
            · simpa [hy, Function.update_of_ne hi] using combine_arithmetic_bounds ⟨i, hi⟩
        · simp only [hA', if_neg hG] at hθ
          exact hθ.elim
    have hwn : isi_100 w ≤ k * ℓ := by
      refine (class_sum_norm_le cls y hℓ outside_exceptional_primes).trans (mul_le_mul_of_nonneg_right ?_ hℓ)
      exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin k))
    have h_loc_3877 : ∀ θ, (if projective_tuple_condition cls A (Function.update x j θ) then T j (Function.update x j θ) else 0) ≤
        (if cls θ ∈ A' then TranscendentalParameter.estimate_of_single_depth_weight (cls θ) (scaled_pair_sum θ) w - Ψ (cls θ) w else 0) +
          (if cls θ ∈ A' then ℓ ^ 2 + ℓ * galois_coordinate_eq else 0) := by
      intro θ
      by_cases hg : projective_tuple_condition cls A (Function.update x j θ)
      · have hθ : cls θ ∈ A' := (hlo_168 θ).1 hg
        rw [if_pos hg, if_pos hθ, if_pos hθ]
        have hxj : Function.update x j θ j = θ := by simp
        have hd : dist (tuple_scalar_extension p cls scaled_pair_sum (Function.update x j θ)) w ≤ isi_100 (scaled_pair_sum θ) := by
          have h1 := class_sum_dist_le (p := p) scaled_pair_sum hg.1 j
          rw [h_mem_588 θ, hxj] at h1
          have transformed_vector_eigenvalue : tuple_scalar_extension p cls scaled_pair_sum (Function.update x j θ) = filtration_scalar_extension p cls scaled_pair_sum (Function.update x j θ) := by
            unfold tuple_scalar_extension filtration_scalar_extension
            congr
            funext v
            unfold class_filtration
            congr
          rw [transformed_vector_eigenvalue]
          exact h1
        have hd' : dist (tuple_scalar_extension p cls scaled_pair_sum (Function.update x j θ)) w ≤ ℓ := hd.trans (outside_exceptional_primes θ)
        simp only [hT, hxj]
        have c1 := TranscendentalParameter.depth_weight_lipschitz_bound (tuple_scalar_extension p cls scaled_pair_sum (Function.update x j θ)) w (cls θ) (scaled_pair_sum θ)
        have c2 := hΨ (cls θ) w (tuple_scalar_extension p cls scaled_pair_sum (Function.update x j θ))
        rw [dist_comm] at c2
        have m1 : isi_100 (scaled_pair_sum θ) * dist (tuple_scalar_extension p cls scaled_pair_sum (Function.update x j θ)) w ≤ ℓ * ℓ :=
          mul_le_mul (outside_exceptional_primes θ) hd' dist_nonneg hℓ
        have dot_product_singleton_words : galois_coordinate_eq * dist (tuple_scalar_extension p cls scaled_pair_sum (Function.update x j θ)) w ≤ galois_coordinate_eq * ℓ :=
          mul_le_mul_of_nonneg_left hd' h_le_4752
        have spe_100 : ℓ ^ 2 + ℓ * galois_coordinate_eq = ℓ * ℓ + galois_coordinate_eq * ℓ := by ring
        rw [spe_100]
        linarith
      · have hθ : cls θ ∉ A' := fun h => hg ((hlo_168 θ).2 h)
        rw [if_neg hg, if_neg hθ, if_neg hθ, add_zero]
    calc (𝔼 θ, if projective_tuple_condition cls A (Function.update x j θ) then T j (Function.update x j θ) else 0)
        ≤ 𝔼 θ, ((if cls θ ∈ A' then TranscendentalParameter.estimate_of_single_depth_weight (cls θ) (scaled_pair_sum θ) w - Ψ (cls θ) w else 0) +
            (if cls θ ∈ A' then ℓ ^ 2 + ℓ * galois_coordinate_eq else 0)) := Finset.expect_le_expect fun θ _ => h_loc_3877 θ
      _ = (𝔼 θ, if cls θ ∈ A' then TranscendentalParameter.estimate_of_single_depth_weight (cls θ) (scaled_pair_sum θ) w - Ψ (cls θ) w else 0) +
            𝔼 θ, (if cls θ ∈ A' then ℓ ^ 2 + ℓ * galois_coordinate_eq else 0) := Finset.expect_add_distrib _ _ _
      _ ≤ ε + (ℓ ^ 2 + ℓ * galois_coordinate_eq) := by
          gcongr
          · exact hyp w hwn A' h_le_2572
          · refine (Finset.expect_le_expect fun θ _ => ?_).trans
              (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
            split_ifs
            · exact le_rfl
            · exact hc0
  calc (𝔼 x : Fin k → h_arg_10458, if projective_tuple_condition cls A x then isi_100 (tuple_scalar_extension p cls scaled_pair_sum x) ^ 2 else 0)
      = 𝔼 x : Fin k → h_arg_10458, ((if projective_tuple_condition cls A x then (∑ j, Ψ (cls (x j)) (tuple_scalar_extension p cls scaled_pair_sum x)) -
          (tuple_scalar_extension p cls scaled_pair_sum x).coefficient_bound_of_algebraic_independence else 0) + ∑ j, (if projective_tuple_condition cls A x then T j x else 0)) :=
        Finset.expect_congr rfl fun x _ => exists_ad_nilpotent_eigenvector_of_row_pairings x
    _ = (𝔼 x : Fin k → h_arg_10458, if projective_tuple_condition cls A x then (∑ j, Ψ (cls (x j)) (tuple_scalar_extension p cls scaled_pair_sum x)) -
          (tuple_scalar_extension p cls scaled_pair_sum x).coefficient_bound_of_algebraic_independence else 0) + ∑ j, 𝔼 x : Fin k → h_arg_10458, (if projective_tuple_condition cls A x then T j x else 0) := by
        rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    _ ≤ (𝔼 x : Fin k → h_arg_10458, if projective_tuple_condition cls A x then (∑ j, Ψ (cls (x j)) (tuple_scalar_extension p cls scaled_pair_sum x)) -
          (tuple_scalar_extension p cls scaled_pair_sum x).coefficient_bound_of_algebraic_independence else 0) + ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * galois_coordinate_eq)) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end com_125
