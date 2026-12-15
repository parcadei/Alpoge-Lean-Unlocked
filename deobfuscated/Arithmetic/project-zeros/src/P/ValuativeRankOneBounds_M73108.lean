module
public import P.ValMono_M81603
public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]

def weighted_and_affine_bounds (x : Mri_100 L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem weight_bot (x : Mri_100 L) : x.weighted_and_affine_bounds ⊥ = ⊤ := rfl
@[simp] theorem weighted_bounds_eq_step (x : Mri_100 L) (a : ℝ) : x.weighted_and_affine_bounds a = x.step a := rfl
theorem weighted_affine_bounds_antitone (x : Mri_100 L) : Antitone x.weighted_and_affine_bounds := by
  intro a b h
  induction a <;> induction b <;> simp at h ⊢
  exact x.anti h

def difference_eq_sum_self_pairings (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem pairing_locus_bot : difference_eq_sum_self_pairings ⊥ = univ := by ext; simp [difference_eq_sum_self_pairings]
@[simp] theorem pairing_set_eq_closed_ray (a : ℝ) : difference_eq_sum_self_pairings a = Ici a := by ext; simp [difference_eq_sum_self_pairings]
theorem pairing_set_max_eq_inter (a b : WithBot ℝ) : difference_eq_sum_self_pairings (max a b) = difference_eq_sum_self_pairings a ∩ difference_eq_sum_self_pairings b := by ext; simp [difference_eq_sum_self_pairings]
theorem measurable_set_pairing (a : WithBot ℝ) : MeasurableSet (difference_eq_sum_self_pairings a) := by
  induction a <;> simp

abbrev residue_specialization_field_condition := WithBot ℝ × WithBot ℝ
def exists_hermitian_quadratic_potential (p : residue_specialization_field_condition) : Set (ℝ × ℝ) := difference_eq_sum_self_pairings p.1 ×ˢ difference_eq_sum_self_pairings p.2
def idempotent_glue_mul (x y : Mri_100 L) (p : residue_specialization_field_condition) : L := x.weighted_and_affine_bounds p.1 ⊓ y.weighted_and_affine_bounds p.2

theorem measurable_set_hermitian_potential (p : residue_specialization_field_condition) : MeasurableSet (exists_hermitian_quadratic_potential p) :=
  (measurable_set_pairing _).prod (measurable_set_pairing _)
theorem potential_sup_eq_inter (p q : residue_specialization_field_condition) : exists_hermitian_quadratic_potential (p ⊔ q) = exists_hermitian_quadratic_potential p ∩ exists_hermitian_quadratic_potential q := by
  rw [exists_hermitian_quadratic_potential, exists_hermitian_quadratic_potential, exists_hermitian_quadratic_potential, prod_inter_prod, ← pairing_set_max_eq_inter, ← pairing_set_max_eq_inter]
  rfl
theorem val_glue_eq_val_product (x y : Mri_100 L) (p : residue_specialization_field_condition) : (theta_add_two_smul x y).real (exists_hermitian_quadratic_potential p) = val (idempotent_glue_mul x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [exists_hermitian_quadratic_potential, idempotent_glue_mul, pair_measure_univ, paired_integrals_eq_diagonal, measure_univ_prod_ici, real_ici_prod_univ, measure_upper_rectangle_eq_inf, -Ici_prod_Ici]

theorem inf_sup_glue_eq_product_sup (x y : Mri_100 L) (s t : Finset residue_specialization_field_condition) :
    s.sup (idempotent_glue_mul x y) ⊓ t.sup (idempotent_glue_mul x y) = (s ×ˢ t).sup fun q => idempotent_glue_mul x y (q.1 ⊔ q.2) :=
  inf_sup_pairs_eq_sup x.weighted_affine_bounds_antitone y.weighted_affine_bounds_antitone s t

private theorem sup_inf_glue_eq_sup (x y : Mri_100 L) {J : Type*} (s : Finset J) (p : J → residue_specialization_field_condition) (q : residue_specialization_field_condition) :
    s.sup (fun j => idempotent_glue_mul x y (p j)) ⊓ idempotent_glue_mul x y q = s.sup fun j => idempotent_glue_mul x y (p j ⊔ q) := by
  classical
  simpa [Finset.sup_image, Finset.product_singleton, Finset.sup_map, Function.comp_def] using
    inf_sup_glue_eq_product_sup x y (s.image p) {q}

private theorem inter_biunion_potential_eq_biunion_sup (s t : Finset residue_specialization_field_condition) :
    (⋃ p ∈ s, exists_hermitian_quadratic_potential p) ∩ (⋃ q ∈ t, exists_hermitian_quadratic_potential q) = ⋃ r ∈ s ×ˢ t, exists_hermitian_quadratic_potential (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, potential_sup_eq_inter, exists_prop, Prod.exists]
  aesop

theorem val_sup_eq_measure_union (x y : Mri_100 L) {J : Type*} (s : Finset J) (p : J → residue_specialization_field_condition) :
    val (s.sup fun j => idempotent_glue_mul x y (p j)) = (theta_add_two_smul x y).real (⋃ j ∈ s, exists_hermitian_quadratic_potential (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert k s hk ih =>
    have m := Finset.measurableSet_biUnion s fun j _ => measurable_set_hermitian_potential (p j)
    have h₁ := Con_101.sym_101 (idempotent_glue_mul x y (p k)) (s.sup fun j => idempotent_glue_mul x y (p j))
    have h₂ := measureReal_union_add_inter (μ := theta_add_two_smul x y) (s := exists_hermitian_quadratic_potential (p k)) m
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₃ := ih fun j => p j ⊔ p k
    have e : exists_hermitian_quadratic_potential (p k) ∩ ⋃ j ∈ s, exists_hermitian_quadratic_potential (p j) = ⋃ j ∈ s, exists_hermitian_quadratic_potential (p j ⊔ p k) := by
      simp only [inter_iUnion₂, potential_sup_eq_inter, inter_comm]
    rw [inf_comm, sup_inf_glue_eq_sup] at h₁
    rw [e, ← h₃, val_glue_eq_val_product, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

def ValuativeRankOneBounds (x y : Mri_100 L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset residue_specialization_field_condition, U = s.sup (idempotent_glue_mul x y) ∧ A = ⋃ p ∈ s, exists_hermitian_quadratic_potential p

namespace ValuativeRankOneBounds
variable {x y : Mri_100 L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem box_parametrization_bot : ValuativeRankOneBounds x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem valuative_bounds_glue (p : residue_specialization_field_condition) : ValuativeRankOneBounds x y (idempotent_glue_mul x y p) (exists_hermitian_quadratic_potential p) := ⟨{p}, by simp, by simp⟩
theorem top : ValuativeRankOneBounds x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [idempotent_glue_mul], by simp [exists_hermitian_quadratic_potential]⟩
theorem ana_100 (h : ValuativeRankOneBounds x y U A) (h' : ValuativeRankOneBounds x y V B) : ValuativeRankOneBounds x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem log_quadratic_bound (h : ValuativeRankOneBounds x y U A) (h' : ValuativeRankOneBounds x y V B) : ValuativeRankOneBounds x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r => r.1 ⊔ r.2, ?_, ?_⟩
  · rw [inf_sup_glue_eq_product_sup, Finset.sup_image]; rfl
  · rw [inter_biunion_potential_eq_biunion_sup, Finset.set_biUnion_finset_image]
theorem transfer_of_surjective_reindexing (h : ValuativeRankOneBounds x y U A) : val U = (theta_add_two_smul x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using val_sup_eq_measure_union x y s id
theorem measurable_set_of_valuative_bounds (h : ValuativeRankOneBounds x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ => measurable_set_hermitian_potential p
theorem pow_mul_mem_of_span_mul_le (h : ValuativeRankOneBounds x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb => 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ => 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end ValuativeRankOneBounds

end Mri_100
end Ari_102
