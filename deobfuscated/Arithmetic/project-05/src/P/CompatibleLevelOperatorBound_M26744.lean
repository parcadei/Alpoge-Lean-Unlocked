module
public import P.TruncateEqIffCoeffEq_M14500

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory
open MvPolynomial MultivariatePolynomial_2

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem refinement_add (a b : Mat_100 dep) : exists_ring_maps_with_nilpotent_images p (a + b) = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p b :=
  funext fun _ => map_add _ a b

theorem compatible_level_operator_bound : exists_ring_maps_with_nilpotent_images p (0 : Mat_100 dep) = 0 :=
  funext fun _ => map_zero _

theorem relation_weight_single (v : RelationTerm dep) (l : ι) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  PolynomialRelations_4.weight_single_one_1 _ v

variable (p dep K) in
def augmented_atlas_filtration (l : ι) : Mri_100 (Pol_101 (Pol_101 K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((exists_ring_maps_with_nilpotent_images p a l + exists_ring_maps_with_nilpotent_images p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [PolynomialRelations_4.eq_zero_of_mem_constant_support ha, compatible_level_operator_bound]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', refinement_add, refinement_add]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem witt_product_mem_filtration (l : ι) (I a : Mat_100 dep) (c : K) :
    (monomial I (monomial a c) : Pol_101 (Pol_101 K dep) dep) ∈ (augmented_atlas_filtration p dep K l).F (exists_ring_maps_with_nilpotent_images p a l + exists_ring_maps_with_nilpotent_images p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem variable_mem_augmented_filtration (l : ι) (v : RelationTerm dep) :
    eventually_distance_bound_of_rationality p dep K (X v) ∈ (augmented_atlas_filtration p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have exists_weighted_homogeneous_monic_relation : ∀ t : RelationTerm dep, ((exists_ring_maps_with_nilpotent_images p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [relation_weight_single]
    split_ifs <;> simp
  have hw : witt_coefficient_condition (augmented_atlas_filtration p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : Pol_101 K dep →+* Pol_101 (Pol_101 K dep) dep) (exists_universal_support_polynomial p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := witt_product_mem_filtration (p := p) l 0 (Finsupp.single (relation_term_of_lt _ i hi') 1) (1 : K)
    rw [compatible_level_operator_bound, Pi.zero_apply, add_zero, exists_weighted_homogeneous_monic_relation] at h
    rw [WittVector.map_coeff, coeff_universal_polynomial_of_lt hi']
    exact h
  have he : witt_coefficient_condition (augmented_atlas_filtration p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (exists_universal_support_polynomial p dep (Pol_101 K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := witt_product_mem_filtration (p := p) l (Finsupp.single (relation_term_of_lt _ i hi') 1) 0 (1 : K)
    rw [compatible_level_operator_bound, Pi.zero_apply, zero_add, exists_weighted_homogeneous_monic_relation] at h
    rw [coeff_universal_polynomial_of_lt hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [witt_sum_coeff]
  convert h using 2
  split_ifs <;> simp

theorem monomial_mem_augmented_filtration (l : ι) (b : Mat_100 dep) (c : K) :
    eventually_distance_bound_of_rationality p dep K (monomial b c) ∈ (augmented_atlas_filtration p dep K l).F (exists_ring_maps_with_nilpotent_images p b l) := by
  have hC : ∀ c : K, algebraMap K (Pol_101 (Pol_101 K dep) dep) c ∈ (augmented_atlas_filtration p dep K l).F 0 := fun c => by
    have h := witt_product_mem_filtration (p := p) l (0 : Mat_100 dep) 0 c
    rw [compatible_level_operator_bound] at h
    exact h
  rw [aeval_unique (eventually_distance_bound_of_rationality p dep K)]
  refine Mri_100.eval_mem_complexity_filtration _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => variable_mem_augmented_filtration l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact weight_int_cast b

theorem filtration_weight_add {I a : Mat_100 dep} {Q : Pol_101 K dep} (ha : a ∈ ((eventually_distance_bound_of_rationality p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, exists_ring_maps_with_nilpotent_images p b = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (monomial_mem_augmented_filtration l b _ I a hab).symm

end Ari_102.Pri_101.PolynomialElimination_2.MultivariatePolynomialTheory
