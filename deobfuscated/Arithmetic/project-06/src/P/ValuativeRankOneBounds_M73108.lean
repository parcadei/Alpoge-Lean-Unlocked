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
theorem weighted_affine_bounds_antitone (x : Mri_100 L) : Antitone x.weighted_and_affine_bounds := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def difference_eq_sum_self_pairings (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem pairing_locus_bot : difference_eq_sum_self_pairings ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem pairing_set_eq_closed_ray (a : ℝ) : difference_eq_sum_self_pairings a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem pairing_set_max_eq_inter (a b : WithBot ℝ) : difference_eq_sum_self_pairings (max a b) = difference_eq_sum_self_pairings a ∩ difference_eq_sum_self_pairings b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurable_set_pairing (a : WithBot ℝ) : MeasurableSet (difference_eq_sum_self_pairings a) := by
  induction a <;> simp

abbrev residue_specialization_field_condition := WithBot ℝ × WithBot ℝ
def exists_hermitian_quadratic_potential (p : residue_specialization_field_condition) : Set (ℝ × ℝ) := difference_eq_sum_self_pairings p.1 ×ˢ difference_eq_sum_self_pairings p.2
def idempotent_glue_mul (x y : Mri_100 L) (p : residue_specialization_field_condition) : L := x.weighted_and_affine_bounds p.1 ⊓ y.weighted_and_affine_bounds p.2

theorem measurable_set_hermitian_potential (p : residue_specialization_field_condition) : MeasurableSet (exists_hermitian_quadratic_potential p) := (measurable_set_pairing _).prod (measurable_set_pairing _)
theorem potential_sup_eq_inter (p q : residue_specialization_field_condition) : exists_hermitian_quadratic_potential (p ⊔ q) = exists_hermitian_quadratic_potential p ∩ exists_hermitian_quadratic_potential q := by
  rw [exists_hermitian_quadratic_potential, exists_hermitian_quadratic_potential, exists_hermitian_quadratic_potential, prod_inter_prod, ← pairing_set_max_eq_inter, ← pairing_set_max_eq_inter]; rfl
theorem val_glue_eq_val_product (x y : Mri_100 L) (p : residue_specialization_field_condition) : (theta_add_two_smul x y).real (exists_hermitian_quadratic_potential p) = val (idempotent_glue_mul x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [exists_hermitian_quadratic_potential, idempotent_glue_mul, pairing_locus_bot, pairing_set_eq_closed_ray, weight_bot, weighted_bounds_eq_step, inf_top_eq,
    top_inf_eq, measure_upper_rectangle_eq_inf, real_ici_prod_univ, measure_univ_prod_ici]
  rw [univ_prod_univ, pair_measure_univ, paired_integrals_eq_diagonal]

theorem inf_sup_glue_eq_product_sup (x y : Mri_100 L) (s t : Finset residue_specialization_field_condition) :
    s.sup (idempotent_glue_mul x y) ⊓ t.sup (idempotent_glue_mul x y) = (s ×ˢ t).sup fun q => idempotent_glue_mul x y (q.1 ⊔ q.2) :=
  inf_sup_pairs_eq_sup x.weighted_affine_bounds_antitone y.weighted_affine_bounds_antitone s t

theorem val_sup_eq_measure_union (x y : Mri_100 L) {J : Type*} (s : Finset J) (p : J → residue_specialization_field_condition) :
    val (s.sup fun j => idempotent_glue_mul x y (p j)) = (theta_add_two_smul x y).real (⋃ j ∈ s, exists_hermitian_quadratic_potential (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => idempotent_glue_mul x y (p i)) ⊓ idempotent_glue_mul x y (p j) = s.sup fun i => idempotent_glue_mul x y (p i ⊔ p j) := by
      have := inf_sup_glue_eq_product_sup x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, exists_hermitian_quadratic_potential (p i)) ∩ exists_hermitian_quadratic_potential (p j) = ⋃ i ∈ s, exists_hermitian_quadratic_potential (p i ⊔ p j) := by
      simp only [potential_sup_eq_inter, iUnion_inter]
    have h₁ := Con_101.sym_101 (s.sup fun i => idempotent_glue_mul x y (p i)) (idempotent_glue_mul x y (p j))
    have h₂ := measureReal_union_add_inter (μ := theta_add_two_smul x y) (s := ⋃ i ∈ s, exists_hermitian_quadratic_potential (p i)) (measurable_set_hermitian_potential (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← val_glue_eq_val_product] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def ValuativeRankOneBounds (x y : Mri_100 L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset residue_specialization_field_condition, U = s.sup (idempotent_glue_mul x y) ∧ A = ⋃ p ∈ s, exists_hermitian_quadratic_potential p

namespace ValuativeRankOneBounds
variable {x y : Mri_100 L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem box_parametrization_bot : ValuativeRankOneBounds x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem valuative_bounds_glue (p : residue_specialization_field_condition) : ValuativeRankOneBounds x y (idempotent_glue_mul x y p) (exists_hermitian_quadratic_potential p) := ⟨{p}, by simp, by simp⟩
theorem top : ValuativeRankOneBounds x y ⊤ univ := by simpa [idempotent_glue_mul, exists_hermitian_quadratic_potential] using valuative_bounds_glue (x := x) (y := y) (⊥, ⊥)
theorem ana_100 (h : ValuativeRankOneBounds x y U A) (h' : ValuativeRankOneBounds x y V B) : ValuativeRankOneBounds x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem log_quadratic_bound (h : ValuativeRankOneBounds x y U A) (h' : ValuativeRankOneBounds x y V B) : ValuativeRankOneBounds x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [inf_sup_glue_eq_product_sup, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [potential_sup_eq_inter, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem transfer_of_surjective_reindexing (h : ValuativeRankOneBounds x y U A) : val U = (theta_add_two_smul x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact val_sup_eq_measure_union x y s id
theorem measurable_set_of_valuative_bounds (h : ValuativeRankOneBounds x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurable_set_hermitian_potential p
theorem pow_mul_mem_of_span_mul_le (h : ValuativeRankOneBounds x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : Mri_100 L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.weighted_and_affine_bounds a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end ValuativeRankOneBounds

end Mri_100
end Ari_102
