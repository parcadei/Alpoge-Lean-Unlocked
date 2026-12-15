import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.IterateIdealSucc_M70167
import R.LeIdealTransform_M25312
import R.DifferentialBasisOfUnitDet_M20108

namespace SchemeGeometry_7

namespace PolynomialGeometry

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem log_coordinate_derivation_mem (h : ι) :
    exists_geometric_bound_of_generators k ι S h • coordinate_derivation_2 k ι S h ∈
      tangent_derivations k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) :=
  smul_mem_log_derivations k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S))
    (Ideal.mem_span_singleton_self (exists_geometric_bound_of_generators k ι S h)) (coordinate_derivation_2 k ι S h)

theorem transverse_coordinate_derivation_mem {i h : ι} (h_loc_17198 : i ≠ h) :
    coordinate_derivation_2 k ι S i ∈ tangent_derivations k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) := by
  rw [derivation_preserves_principal_ideal_iff, coordinate_eval_ne k ι S i h h_loc_17198]
  exact Submodule.zero_mem _

theorem coordinate_mul_derivation_mem_transform (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    exists_geometric_bound_of_generators k ι S h * coordinate_derivation_2 k ι S h g ∈
      ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J := by
  have hmem := derivation_mem_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J
    (exists_geometric_bound_of_generators k ι S h • coordinate_derivation_2 k ι S h)
    (log_coordinate_derivation_mem k ι S h) hg
  simpa [smul_eq_mul] using hmem

theorem coordinate_derivation_mem_transform {i h : ι} (h_loc_17198 : i ≠ h) (J : Ideal S) {g : S}
    (hg : g ∈ J) :
    coordinate_derivation_2 k ι S i g ∈ ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J :=
  derivation_mem_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J
    (coordinate_derivation_2 k ι S i) (transverse_coordinate_derivation_mem k ι S h_loc_17198) hg

def coordinate_ideal_of_ideal (h : ι) (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ g ∈ J, coordinate_derivation_2 k ι S h g = x}

private theorem coordinate_ideal_eq_sup_span (h : ι) (J : Ideal S) :
    coordinate_ideal_of_ideal k ι S h J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, coordinate_derivation_2 k ι S h g = x} := rfl

theorem ideal_le_coordinate_ideal (h : ι) (J : Ideal S) : J ≤ coordinate_ideal_of_ideal k ι S h J := by
  rw [coordinate_ideal_eq_sup_span]
  exact le_sup_left

theorem derivative_mem_coordinate_ideal (h : ι) (J : Ideal S) {g : S} (hg : g ∈ J) :
    coordinate_derivation_2 k ι S h g ∈ coordinate_ideal_of_ideal k ι S h J := by
  rw [coordinate_ideal_eq_sup_span]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩)

theorem coordinate_ideal_le_iff (h : ι) (J K : Ideal S) :
    coordinate_ideal_of_ideal k ι S h J ≤ K ↔ J ≤ K ∧ ∀ g ∈ J, coordinate_derivation_2 k ι S h g ∈ K := by
  rw [coordinate_ideal_eq_sup_span, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g hg => h2 ⟨g, hg, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact h2 g hg

theorem coordinate_ideal_le_1 (h : ι) {J K : Ideal S} (hJK : J ≤ K)
    (hD : ∀ g ∈ J, coordinate_derivation_2 k ι S h g ∈ K) : coordinate_ideal_of_ideal k ι S h J ≤ K :=
  (coordinate_ideal_le_iff k ι S h J K).mpr ⟨hJK, hD⟩

theorem coordinate_ideal_monotone (h : ι) : Monotone (coordinate_ideal_of_ideal k ι S h) := by
  intro I J hIJ
  rw [coordinate_ideal_le_iff]
  refine ⟨hIJ.trans (ideal_le_coordinate_ideal k ι S h J), fun g hg => ?_⟩
  exact derivative_mem_coordinate_ideal k ι S h J (hIJ hg)

theorem coordinate_ideal_mono (h : ι) {I J : Ideal S} (hIJ : I ≤ J) :
    coordinate_ideal_of_ideal k ι S h I ≤ coordinate_ideal_of_ideal k ι S h J :=
  coordinate_ideal_monotone k ι S h hIJ

theorem coordinate_ideal_le_relative (h : ι) (J : Ideal S) :
    coordinate_ideal_of_ideal k ι S h J ≤ relative_ideal_transform_1 k J := by
  rw [coordinate_ideal_le_iff]
  refine ⟨ideal_le_enlargement k J, fun g hg => ?_⟩
  exact derivation_mem_differential_ideal_1 k J (coordinate_derivation_2 k ι S h) hg

theorem coordinate_derivation_mem_of_mem_span (h : ι) {G : Set S} {T : Ideal S}
    (h_loc_5913 : Ideal.span G ≤ T) (hG : ∀ g ∈ G, coordinate_derivation_2 k ι S h g ∈ T)
    {g : S} (hg : g ∈ Ideal.span G) : coordinate_derivation_2 k ι S h g ∈ T :=
  derivation_mem_of_span_1 (coordinate_derivation_2 k ι S h) h_loc_5913 hG hg

def iterate_coordinate_ideal (h : ι) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | l + 1, J => coordinate_ideal_of_ideal k ι S h (iterate_coordinate_ideal h l J)

theorem iterate_coordinate_ideal_zero (h : ι) (J : Ideal S) :
    iterate_coordinate_ideal k ι S h 0 J = J := rfl

theorem iterate_coordinate_ideal_succ (h : ι) (l : ℕ) (J : Ideal S) :
    iterate_coordinate_ideal k ι S h (l + 1) J =
      coordinate_ideal_of_ideal k ι S h (iterate_coordinate_ideal k ι S h l J) := rfl

theorem iterate_coordinate_ideal_one (h : ι) (J : Ideal S) :
    iterate_coordinate_ideal k ι S h 1 J = coordinate_ideal_of_ideal k ι S h J := rfl

theorem le_iterate_coordinate_ideal (h : ι) (l : ℕ) (J : Ideal S) :
    J ≤ iterate_coordinate_ideal k ι S h l J := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
      rw [iterate_coordinate_ideal_succ]
      exact ih.trans (ideal_le_coordinate_ideal k ι S h _)

theorem monotone_iterate_coordinate_ideal (h : ι) (l : ℕ) :
    Monotone (iterate_coordinate_ideal k ι S h l) := by
  induction l with
  | zero =>
      intro I J hIJ
      exact hIJ
  | succ l ih =>
      intro I J hIJ
      rw [iterate_coordinate_ideal_succ, iterate_coordinate_ideal_succ]
      exact coordinate_ideal_monotone k ι S h (ih hIJ)

theorem iterate_coordinate_ideal_le_succ (h : ι) (l : ℕ) (J : Ideal S) :
    iterate_coordinate_ideal k ι S h l J ≤ iterate_coordinate_ideal k ι S h (l + 1) J := by
  rw [iterate_coordinate_ideal_succ]
  exact ideal_le_coordinate_ideal k ι S h _

theorem iterate_coordinate_ideal_add (h : ι) (l m : ℕ) (J : Ideal S) :
    iterate_coordinate_ideal k ι S h (l + m) J =
      iterate_coordinate_ideal k ι S h l (iterate_coordinate_ideal k ι S h m J) := by
  induction l with
  | zero => rw [Nat.zero_add, iterate_coordinate_ideal_zero]
  | succ l ih =>
      rw [Nat.succ_add, iterate_coordinate_ideal_succ, iterate_coordinate_ideal_succ, ih]

theorem iterate_coordinate_ideal_mono_index (h : ι) {l l' : ℕ} (hl : l ≤ l') (J : Ideal S) :
    iterate_coordinate_ideal k ι S h l J ≤ iterate_coordinate_ideal k ι S h l' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm l d, iterate_coordinate_ideal_add]
  exact le_iterate_coordinate_ideal k ι S h d _

theorem iterate_coordinate_ideal_le_iterate_transform (h : ι) (l : ℕ) (J : Ideal S) :
    iterate_coordinate_ideal k ι S h l J ≤ iterate_ideal_operation k l J := by
  induction l with
  | zero => rw [iterate_coordinate_ideal_zero, iterate_ideal_zero]
  | succ l ih =>
      rw [iterate_coordinate_ideal_succ, iterate_ideal_succ]
      exact (coordinate_ideal_le_relative k ι S h _).trans (relative_ideal_transform_monotone k ih)

private def derivation_eval_add_hom (g : S) : Derivation k S S →+ S where
  toFun D := D g
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
  [Algebra.FormallyEtale (MvPolynomial ι k) S] in
private theorem derivation_sum_apply_1 (s : Finset ι) (f : ι → Derivation k S S) (g : S) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum (derivation_eval_add_hom k S g) f s

theorem derivation_eq_sum_coordinate [Fintype ι] (D : Derivation k S S) (g : S) :
    D g = ∑ i, D (exists_geometric_bound_of_generators k ι S i) * coordinate_derivation_2 k ι S i g := by
  have h1 : D g = (∑ i, D (exists_geometric_bound_of_generators k ι S i) • coordinate_derivation_2 k ι S i : Derivation k S S) g :=
    congrArg (fun E : Derivation k S S => E g) (derivation_eq_sum_coordinate_derivations k ι S D)
  have h2 : (∑ i, D (exists_geometric_bound_of_generators k ι S i) • coordinate_derivation_2 k ι S i : Derivation k S S) g
      = ∑ i, D (exists_geometric_bound_of_generators k ι S i) * coordinate_derivation_2 k ι S i g :=
    derivation_sum_apply_1 k ι S Finset.univ (fun i => D (exists_geometric_bound_of_generators k ι S i) • coordinate_derivation_2 k ι S i) g
  exact h1.trans h2

private theorem relative_transform_le_sup [Fintype ι] (h : ι) (I : Ideal S) :
    relative_ideal_transform_1 k I ≤
      ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) I ⊔ coordinate_ideal_of_ideal k ι S h I := by
  rw [derivative_ideal_le_iff]
  refine ⟨(le_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) I).trans le_sup_left, ?_⟩
  intro D g hg
  rw [derivation_eq_sum_coordinate k ι S D g]
  refine Ideal.sum_mem _ ?_
  intro i _
  by_cases hi : i = h
  · rw [hi]
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_left _ _ (derivative_mem_coordinate_ideal k ι S h I hg))
  · exact Submodule.mem_sup_left
      (Ideal.mul_mem_left _ _ (coordinate_derivation_mem_transform k ι S hi I hg))

private def log_derivative_preimage_ideal (h : ι) (K : Ideal S) : Ideal S where
  carrier := {g : S | g ∈ K ∧ coordinate_derivation_2 k ι S h g ∈ K}
  add_mem' := by
    intro a b ha hb
    obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨Submodule.add_mem K harnack_imaginary_part hb1, ?_⟩
    rw [map_add]
    exact Submodule.add_mem K polynomial_differentiation hb2
  zero_mem' := by
    refine ⟨Submodule.zero_mem K, ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem K
  smul_mem' := by
    intro c x hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨Ideal.mul_mem_left K c hx1, ?_⟩
    have hl : coordinate_derivation_2 k ι S h (c * x)
        = c * coordinate_derivation_2 k ι S h x + x * coordinate_derivation_2 k ι S h c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    show coordinate_derivation_2 k ι S h (c * x) ∈ K
    rw [hl]
    exact Submodule.add_mem K (Ideal.mul_mem_left K c hx2) (Ideal.mul_mem_right _ K hx1)

private theorem mem_derivation_submodule_iff (h : ι) (K : Ideal S) (g : S) :
    g ∈ log_derivative_preimage_ideal k ι S h K ↔ g ∈ K ∧ coordinate_derivation_2 k ι S h g ∈ K := Iff.rfl

private theorem coordinate_transform_le_transform [Fintype ι] [DecidableEq ι] (h : ι) (I : Ideal S) :
    coordinate_ideal_of_ideal k ι S h
        (ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) I) ≤
      ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) (coordinate_ideal_of_ideal k ι S h I) := by
  have key : ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) I ≤
      log_derivative_preimage_ideal k ι S h
        (ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S))
          (coordinate_ideal_of_ideal k ι S h I)) := by
    rw [ideal_transform_le_iff]
    constructor
    · intro g hg
      rw [mem_derivation_submodule_iff]
      refine ⟨?_, ?_⟩
      · exact le_ideal_transform k _ _ (ideal_le_coordinate_ideal k ι S h I hg)
      · exact le_ideal_transform k _ _ (derivative_mem_coordinate_ideal k ι S h I hg)
    · intro D hD y hy
      rw [mem_derivation_submodule_iff]
      have h_mem_2477 : D (exists_geometric_bound_of_generators k ι S h) ∈ Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S) :=
        (derivation_preserves_principal_ideal_iff k (exists_geometric_bound_of_generators k ι S h) D).mp hD
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h_mem_2477
      refine ⟨?_, ?_⟩
      · exact ideal_transform_monotone k _ (ideal_le_coordinate_ideal k ι S h I)
          (derivation_mem_ideal_transform k _ I D hD hy)
      · rw [derivation_eq_sum_coordinate k ι S D y]
        rw [map_sum]
        refine Ideal.sum_mem _ ?_
        intro i _
        rw [Derivation.leibniz]
        refine Submodule.add_mem _ ?_ ?_
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul, ← hc, mul_assoc]
            refine Ideal.mul_mem_left _ _ ?_
            exact coordinate_mul_derivation_mem_transform k ι S h
              (coordinate_ideal_of_ideal k ι S h I)
              (derivative_mem_coordinate_ideal k ι S h I hy)
          · rw [smul_eq_mul, formally_etale_coordinate_derivations k ι S h i y]
            refine Ideal.mul_mem_left _ _ ?_
            exact coordinate_derivation_mem_transform k ι S hi
              (coordinate_ideal_of_ideal k ι S h I)
              (derivative_mem_coordinate_ideal k ι S h I hy)
        · by_cases hi : i = h
          · rw [hi, smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact le_ideal_transform k _ _ (derivative_mem_coordinate_ideal k ι S h I hy)
          · rw [smul_eq_mul]
            refine Ideal.mul_mem_right _ _ ?_
            exact ideal_transform_monotone k _ (ideal_le_coordinate_ideal k ι S h I)
              (coordinate_derivation_mem_transform k ι S hi I hy)
  refine coordinate_ideal_le_1 k ι S h ?_ ?_
  · intro g hg
    exact ((mem_derivation_submodule_iff k ι S h _ g).mp (key hg)).1
  · intro g hg
    exact ((mem_derivation_submodule_iff k ι S h _ g).mp (key hg)).2

private theorem coordinate_iterate_transform_le [Fintype ι] [DecidableEq ι] (h : ι) (m : ℕ)
    (I : Ideal S) :
    coordinate_ideal_of_ideal k ι S h
        (iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) m I) ≤
      iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) m
        (coordinate_ideal_of_ideal k ι S h I) := by
  induction m with
  | zero => exact le_of_eq (by simp only [iterate_transform_zero])
  | succ m ih =>
      rw [iterate_ideal_transform_succ, iterate_ideal_transform_succ]
      exact (coordinate_transform_le_transform k ι S h _).trans (ideal_transform_monotone k _ ih)

theorem iterate_ideal_le_sup_transforms [Fintype ι] [DecidableEq ι]
    (h : ι) (n : ℕ) (J : Ideal S) :
    iterate_ideal_operation k n J ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) (n - l)
          (iterate_coordinate_ideal k ι S h l J) := by
  induction n with
  | zero =>
      rw [iterate_ideal_zero]
      exact le_iSup₂ (f := fun m (_ : m ≤ 0) =>
        iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) (0 - m)
          (iterate_coordinate_ideal k ι S h m J)) 0 le_rfl
  | succ n ih =>
      rw [iterate_ideal_succ]
      refine le_trans (relative_ideal_transform_monotone k ih) ?_
      refine le_trans (relative_transform_sup_le k _) ?_
      refine iSup_le fun l => ?_
      refine le_trans (relative_transform_sup_le k _) ?_
      refine iSup_le fun hl => ?_
      refine le_trans (relative_transform_le_sup k ι S h _) ?_
      refine sup_le ?_ ?_
      · rw [← iterate_ideal_transform_succ, show n - l + 1 = n + 1 - l from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) (n + 1 - m)
            (iterate_coordinate_ideal k ι S h m J)) l (by omega)
      · refine le_trans (coordinate_iterate_transform_le k ι S h (n - l) _) ?_
        rw [← iterate_coordinate_ideal_succ, show n - l = n + 1 - (l + 1) from by omega]
        exact le_iSup₂ (f := fun m (_ : m ≤ n + 1) =>
          iterate_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) (n + 1 - m)
            (iterate_coordinate_ideal k ι S h m J)) (l + 1) (by omega)

theorem log_derivations_eq_insert_image [Fintype ι] (h : ι) :
    tangent_derivations k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) =
      Submodule.span S
        (insert (exists_geometric_bound_of_generators k ι S h • coordinate_derivation_2 k ι S h)
          ((fun i => coordinate_derivation_2 k ι S i) '' {i : ι | i ≠ h})) := by
  refine le_antisymm ?_ ?_
  · intro D hD
    rw [derivation_preserves_principal_ideal_iff] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [derivation_eq_sum_coordinate_derivations k ι S D]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
  · rw [Submodule.span_le]
    rintro D (rfl | ⟨i, hi, rfl⟩)
    · exact log_coordinate_derivation_mem k ι S h
    · exact transverse_coordinate_derivation_mem k ι S hi

theorem log_derivative_bound_iff [Fintype ι] (h : ι) (J K : Ideal S) :
    ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J ≤ K ↔
      J ≤ K ∧ (∀ g ∈ J, exists_geometric_bound_of_generators k ι S h * coordinate_derivation_2 k ι S h g ∈ K) ∧
        ∀ i : ι, i ≠ h → ∀ g ∈ J, coordinate_derivation_2 k ι S i g ∈ K := by
  constructor
  · intro hle
    refine ⟨(le_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J).trans hle, ?_, ?_⟩
    · intro g hg
      exact hle (coordinate_mul_derivation_mem_transform k ι S h J hg)
    · intro i hi g hg
      exact hle (coordinate_derivation_mem_transform k ι S hi J hg)
  · rintro ⟨h1, h2, h3⟩
    rw [ideal_transform_le_iff]
    refine ⟨h1, ?_⟩
    intro D hD g hg
    rw [derivation_preserves_principal_ideal_iff] at hD
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hD
    rw [derivation_eq_sum_coordinate k ι S D g]
    refine Ideal.sum_mem _ ?_
    intro i _
    by_cases hi : i = h
    · rw [hi, ← hc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (h2 g hg)
    · exact Ideal.mul_mem_left _ _ (h3 i hi g hg)

theorem coordinate_ideal_eq_sup_spans [Fintype ι] (h : ι) (J : Ideal S) :
    ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J =
      J ⊔ Ideal.span {x : S | ∃ g ∈ J, exists_geometric_bound_of_generators k ι S h * coordinate_derivation_2 k ι S h g = x} ⊔
        ⨆ i : {i : ι // i ≠ h}, Ideal.span {x : S | ∃ g ∈ J, coordinate_derivation_2 k ι S i.1 g = x} := by
  refine le_antisymm ?_ ?_
  · rw [log_derivative_bound_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact le_sup_of_le_left le_sup_left
    · intro g hg
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span ⟨g, hg, rfl⟩))
    · intro i hi g hg
      refine Submodule.mem_sup_right ?_
      exact le_iSup (fun j : {j : ι // j ≠ h} =>
          Ideal.span {x : S | ∃ g ∈ J, coordinate_derivation_2 k ι S j.1 g = x}) ⟨i, hi⟩
        (Ideal.subset_span ⟨g, hg, rfl⟩)
  · refine sup_le (sup_le (le_ideal_transform k _ J) ?_) ?_
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact coordinate_mul_derivation_mem_transform k ι S h J hg
    · refine iSup_le ?_
      rintro ⟨i, hi⟩
      rw [Ideal.span_le]
      rintro x ⟨g, hg, rfl⟩
      exact coordinate_derivation_mem_transform k ι S hi J hg

theorem coordinate_ideal_eq_span_union [Fintype ι] (h : ι) (J : Ideal S) :
    ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J =
      Ideal.span ((J : Set S) ∪
        {x : S | ∃ g ∈ J, exists_geometric_bound_of_generators k ι S h * coordinate_derivation_2 k ι S h g = x} ∪
        {x : S | ∃ i : ι, i ≠ h ∧ ∃ g ∈ J, coordinate_derivation_2 k ι S i g = x}) := by
  refine le_antisymm ?_ ?_
  · rw [log_derivative_bound_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inl hg))
    · intro g hg
      exact Ideal.subset_span (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · intro i hi g hg
      exact Ideal.subset_span (Or.inr ⟨i, hi, g, hg, rfl⟩)
  · rw [Ideal.span_le]
    rintro x ((hx | ⟨g, hg, rfl⟩) | ⟨i, hi, g, hg, rfl⟩)
    · exact le_ideal_transform k (Ideal.span ({exists_geometric_bound_of_generators k ι S h} : Set S)) J hx
    · exact coordinate_mul_derivation_mem_transform k ι S h J hg
    · exact coordinate_derivation_mem_transform k ι S hi J hg

end PolynomialGeometry

end SchemeGeometry_7
