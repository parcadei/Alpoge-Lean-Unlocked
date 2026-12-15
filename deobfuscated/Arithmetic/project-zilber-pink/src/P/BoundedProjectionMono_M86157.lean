module

public import P.ProjectionZeroImp_M08508
public import P.UniformCriterionIffCongruent_M26108

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable {A : DenseRationalPlaceSystem} {σ : Type}

theorem list_mem_constraint_locus {Γ : Type} (Z : characteristic_locus → Γ) (u : σ → A.M.F) (l : List σ) (hu : ∀ j ∈ l, bou_100 Z (u j)) :
    bou_100 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (box_cone_and_is_closed_of_bounded_parameters Z).1.zero
  | cons j l ih =>
    exact (box_cone_and_is_closed_of_bounded_parameters Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem projection_fold_eq_zero (u : σ → A.M.F) (hu : ∀ j, (u j).mul_volume_ball_le_lintegral_of_circle_average = 0) (l : List σ) :
    ((l.map u).foldr (· ⊞₂ ·) 0).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  induction l with
  | nil => exact Mri_100.projection_eq_zero_of_galois
  | cons j l ih => simp only [List.map_cons, List.foldr_cons]; rw [Mri_100.filtration_sum_projection, hu j, ih, add_zero]

theorem bounded_projection_mono {I K : Finset prime_measure_index} {x : A.M.F} (h : bou_100 (fin_110 I) x) (hIK : I ⊆ K) : bou_100 (fin_110 K) x :=
  h.mono (FiniteSetMeasure.trace_bound_observable_of_projection ((FiniteSetMeasure.finite_coordinate_projection_depends_on I).mono (by exact_mod_cast hIK)))

theorem independent_coordinate_projections {K M : Finset prime_measure_index} (h : Disjoint K M) : Indep (fin_110 K) (fin_110 M) :=
  indep_of_disjoint_supports (FiniteSetMeasure.finite_coordinate_projection_depends_on K) (FiniteSetMeasure.finite_coordinate_projection_depends_on M) h

variable [DecidableEq σ]

theorem polar_projection_family_bound (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (u : σ → A.M.F)
    (I : σ → Finset prime_measure_index) (hu : ∀ j, satisfies_masked_bounds A (u j)) (huf : ∀ j, bou_100 (fin_110 (I j)) (u j))
    (hu0 : ∀ j, (u j).mul_volume_ball_le_lintegral_of_circle_average = 0) (S : Set σ) (h_loc_99 : ∀ j ∈ S, matrix_family_bilinear_form y (u j) = 0) :
    ∀ (l : List σ) (K : Finset prime_measure_index) (x : A.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → bou_100 (fin_110 K) x → x.mul_volume_ball_le_lintegral_of_circle_average = 0 →
      (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent x) ≤ (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  induction l with
  | nil => intro K x _ _ _ _ _; simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr
      ⟨hK j (by simp), (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hK k (by simp [List.mem_toFinset.mp hk])⟩
    have h_loc_11604 : bou_100 (fin_110 (I j ∪ l.toFinset.biUnion I)) (u j) := bounded_projection_mono (huf j) Finset.subset_union_left
    have h_le_5627 : bou_100 (fin_110 (I j ∪ l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      list_mem_constraint_locus _ u l fun k hk => bounded_projection_mono (huf k)
        ((Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans Finset.subset_union_right)
    have h_loc_20502 := (indep_dist_and_assoc (independent_coordinate_projections hKM) (mem_polar_cone_of_action_eq_zero hx0) hx h_loc_11604 h_le_5627).2
    rw [h_loc_20502]
    obtain ⟨p, hp1, hp2⟩ := hu j
    have h_loc_17870 : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := projection_zero_imp hI ℓ (independent_coordinate_projections h_loc_17870) hp1 (by rw [hp2]; exact huf j) hx hx0 hy
    rw [hp2, h_loc_99 j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ (bounded_projection_mono hx Finset.subset_union_left) _
        (bounded_projection_mono (huf j) Finset.subset_union_right)) (by rw [Mri_100.filtration_sum_projection, hx0, hu0 j, add_zero]))

theorem polar_cone_projection_bound (hI : masked_coefficient_condition_1 A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (u : σ → A.M.F)
    (I : σ → Finset prime_measure_index) (hu : ∀ j, satisfies_masked_bounds A (u j)) (huf : ∀ j, bou_100 (fin_110 (I j)) (u j))
    (hu0 : ∀ j, (u j).mul_volume_ball_le_lintegral_of_circle_average = 0) (i : σ) (h_loc_99 : ∀ j, j ≠ i → matrix_family_bilinear_form y (u j) = 0) (J : Finset prime_measure_index) (ρ : A.M.F)
    (hρ : bou_100 (fin_110 J) ρ) (h_lt_505 : ρ.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent (u i ⊞₂ ρ)) ≤
        (A.pl ℓ).b y ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons j l ih =>
    intro hi hnd blo_104 hp
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    have h_loc_1392 : Disjoint J (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => blo_104 k (by simp [List.mem_toFinset.mp hk])
    have hjl : Disjoint (I j) (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have h_le_8515 : Disjoint J (I j) := blo_104 j (by simp)
    have h_finite_128 : bou_100 (fin_110 (l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      list_mem_constraint_locus _ u l fun k hk => bounded_projection_mono (huf k) (Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk))
    have hF0 := projection_fold_eq_zero u hu0 l
    by_cases hji : j = i
    · subst hji
      have hM : Disjoint J (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr ⟨h_le_8515, h_loc_1392⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := binary_sum_comm _ _
          _ = (ρ ⊞₂ u j) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 :=
            (indep_dist_and_assoc (independent_coordinate_projections hM) (mem_polar_cone_of_action_eq_zero h_lt_505) hρ (bounded_projection_mono (huf j) Finset.subset_union_left)
              (bounded_projection_mono h_finite_128 Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [binary_sum_comm ρ (u j)]
      rw [he]
      exact polar_projection_family_bound hI ℓ hy u I hu huf hu0 {k | k ≠ j} (fun k hk => h_loc_99 k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, blo_104 k (by simp [hk])⟩) hp.2
        ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ (bounded_projection_mono (huf j) Finset.subset_union_left) _
          (bounded_projection_mono hρ Finset.subset_union_right)) (by rw [Mri_100.filtration_sum_projection, hu0 j, h_lt_505, add_zero])
    · have intermediate_valuation_condition_holds_2 : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hji
        · exact h
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨h_loc_1392, h_le_8515⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [binary_sum_comm _ ρ, binary_sum_comm (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (indep_dist_and_assoc (independent_coordinate_projections hM) (mem_polar_cone_of_action_eq_zero h_lt_505) hρ (bounded_projection_mono h_finite_128 Finset.subset_union_left)
              (bounded_projection_mono (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [binary_sum_comm ρ]
      rw [he]
      obtain ⟨p, hp1, hp2⟩ := hu j
      have h_loc_17870 : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, h_le_8515.symm⟩
      have hoff := projection_zero_imp hI ℓ (independent_coordinate_projections h_loc_17870) hp1 (by rw [hp2]; exact huf j)
        ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ (bounded_projection_mono h_finite_128 Finset.subset_union_left) _ (bounded_projection_mono hρ Finset.subset_union_right))
        (by rw [Mri_100.filtration_sum_projection, hF0, h_lt_505, add_zero]) hy
      rw [hp2, h_loc_99 j hji, add_zero] at hoff
      exact (ih intermediate_valuation_condition_holds_2 hnd.2 (fun k hk => blo_104 k (by simp [hk])) hp.2).trans hoff

end com_125
