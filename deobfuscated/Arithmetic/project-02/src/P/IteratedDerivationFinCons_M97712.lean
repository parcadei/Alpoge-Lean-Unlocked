import P.CMFieldProperties_M94889

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds Function

variable {d D : ℕ} {V : Type} [DecidableEq V]

private theorem gen_mul_self {n : ℕ} (i : Fin n) : gen i * gen i = (1 : Order.DirectionalValuationData n) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin n => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem iterated_derivation_fin_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) : exists_eventual_affine_exponent (i :: l) = gen i * exists_eventual_affine_exponent l := by
  simp [exists_eventual_affine_exponent]

private def involution_family_hom {m n : ℕ} (f : Fin m → Order.DirectionalValuationData n) (hf : ∀ i, f i * f i = 1) :
    Order.DirectionalValuationData m →* Order.DirectionalValuationData n :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private theorem lift_generator {m n : ℕ} (f : Fin m → Order.DirectionalValuationData n) (hf : ∀ i, f i * f i = 1)
    (i : Fin m) : involution_family_hom f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private theorem map_list_prod_gen {m n : ℕ} (φ : Order.DirectionalValuationData m →* Order.DirectionalValuationData n) (l : List (Fin m)) :
    φ (exists_eventual_affine_exponent l) = (l.map fun p => φ (gen p)).prod := by
  induction l with
  | nil => simp [exists_eventual_affine_exponent]
  | cons p l ih => rw [iterated_derivation_fin_cons, map_mul, ih]; simp

private theorem projective_chain_estimate {n : ℕ} (exists_bounded_lattice_generators_1 : BoundedIntegralPolynomialData) (g : Order.DirectionalValuationData n) : ∃ l, exists_eventual_affine_exponent l = g :=
  ((exists_bounded_lattice_generators_1 n g).exists).imp fun _ h => h.2

private theorem transpose_sign_of_diag {e : Sym2 V} (he : e.IsDiag) : FiniteGroupBounds.flat_condition_transpose e = 1 := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    ext v
    simp [FiniteGroupBounds.flat_condition_transpose]

private noncomputable def embedding_direction (j : Fin d ↪o Fin D) (p : Fin D) : Order.DirectionalValuationData d :=
  ((partialInv j p).map gen).getD 1

private theorem embedding_sign_mul_self (j : Fin d ↪o Fin D) (p : Fin D) : embedding_direction j p * embedding_direction j p = 1 := by
  unfold embedding_direction
  cases partialInv j p <;> simp [gen_mul_self]

private theorem parity_filter_map_partial_inv (j : Fin d ↪o Fin D) (l : List (Fin D)) :
    (l.map (embedding_direction j)).prod = exists_eventual_affine_exponent (l.filterMap (partialInv j)) := by
  induction l with
  | nil => simp [exists_eventual_affine_exponent]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    unfold embedding_direction
    rcases hp : partialInv j p with _ | i
    · rw [List.filterMap_cons_none hp]; simp
    · rw [List.filterMap_cons_some hp, iterated_derivation_fin_cons]; simp

private theorem steps_filter_map_partial_inv (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : edge_embedding_compatible j ε ε') (l : List (Fin D)) (v : V) :
    translation_bound_of_steps ε v (l.filterMap (partialInv j)) =
      ((translation_bound_of_steps ε' v l).1, (translation_bound_of_steps ε' v l).2.filterMap (partialInv j)) := by
  induction l generalizing v with
  | nil => simp [translation_bound_of_steps]
  | cons p l ih =>
    rcases hp : partialInv j p with _ | i
    · have hpr : p ∉ Set.range j := by
        rintro ⟨i, rfl⟩
        rw [partialInv_left j.injective] at hp
        exact absurd hp (by simp)
      have h_loc_17759 := transpose_sign_of_diag (h.2 p hpr)
      rw [List.filterMap_cons_none hp, ih]
      by_cases wed_100 : v ∈ ε' p <;> simp [translation_bound_of_steps, wed_100, h_loc_17759, hp]
    · have hji : j i = p := (j.injective.isPartialInv i p).1 hp
      subst hji
      rw [List.filterMap_cons_some hp]
      have he := (h.1 i).1
      by_cases wed_100 : v ∈ ε i
      · have hv' : v ∈ ε' (j i) := he ▸ wed_100
        simp [translation_bound_of_steps, wed_100, he, ih, hp]
      · have hv' : v ∉ ε' (j i) := he ▸ wed_100
        simp [translation_bound_of_steps, wed_100, hv', ih]

private theorem steps_map_embedding (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : edge_embedding_compatible j ε ε') (l : List (Fin d)) (v : V) :
    translation_bound_of_steps ε' v (l.map j) = ((translation_bound_of_steps ε v l).1, (translation_bound_of_steps ε v l).2.map j) := by
  induction l generalizing v with
  | nil => simp [translation_bound_of_steps]
  | cons i l ih =>
    have he := (h.1 i).1
    by_cases wed_100 : v ∈ ε i
    · have hv' : v ∈ ε' (j i) := he ▸ wed_100
      simp [translation_bound_of_steps, wed_100, he, ih]
    · have hv' : v ∉ ε' (j i) := he ▸ wed_100
      simp [translation_bound_of_steps, wed_100, hv', ih]

private theorem filter_fin_range_preimage (j : Fin d ↪o Fin D) (S : Finset (Fin D)) :
    ((List.finRange D).filter (· ∈ S)).filterMap (partialInv j) =
      (List.finRange d).filter (· ∈ ({i | j i ∈ S} : Finset (Fin d))) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · refine List.Pairwise.filterMap _ ?_ ((List.pairwise_lt_finRange D).filter _)
    intro p q hpq i hi i' hi'
    rw [← (j.injective.isPartialInv _ _).1 hi, ← (j.injective.isPartialInv _ _).1 hi'] at hpq
    exact j.lt_iff_lt.1 hpq
  · exact (List.pairwise_lt_finRange d).filter _
  · intro i
    simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨p, hp, hpi⟩
      exact (j.injective.isPartialInv _ _).1 hpi ▸ hp
    · intro hi
      exact ⟨j i, hi, partialInv_left j.injective i⟩

theorem finite_group_condition_2 : resolution_base_condition := by
  intro differential_membership_iff d D V _ _ j ε ε' h
  let π := involution_family_hom (embedding_direction j) (embedding_sign_mul_self j)
  let σ := involution_family_hom (fun i => gen (j i)) fun i => gen_mul_self (j i)
  have hπ : ∀ l, π (exists_eventual_affine_exponent l) = exists_eventual_affine_exponent (l.filterMap (partialInv j)) := by
    intro l
    rw [map_list_prod_gen, ← parity_filter_map_partial_inv]
    simp only [π, lift_generator]
  have hσ : ∀ l, σ (exists_eventual_affine_exponent l) = exists_eventual_affine_exponent (l.map j) := by
    intro l
    rw [map_list_prod_gen]
    simp only [σ, lift_generator, exists_eventual_affine_exponent, List.map_map]
    rfl
  have hw := differential_membership_iff.compatibility_condition_15 (d := d) V ε
  have hw' := differential_membership_iff.compatibility_condition_15 (d := D) V ε'
  refine ⟨π, σ, fun i => ⟨?_, ?_⟩, fun p hp => ?_, fun S => ?_, fun v => ⟨fun g => ?_, fun g => ?_⟩⟩
  · simp only [π, lift_generator, embedding_direction, partialInv_left j.injective, Option.map_some, Option.getD_some]
  · simp only [σ, lift_generator]
  · have hn : partialInv j p = none := by
      rcases hq : partialInv j p with _ | i
      · rfl
      · exact absurd ⟨i, (j.injective.isPartialInv i p).1 hq⟩ hp
    simp only [π, lift_generator, embedding_direction, hn, Option.map_none, Option.getD_none]
  · rw [card_le_of_derivative_lower_bound, card_le_of_derivative_lower_bound, hπ, filter_fin_range_preimage]
  · obtain ⟨l, rfl⟩ := projective_chain_estimate differential_membership_iff.normalForm g
    rw [hπ, ((hw v).1 _).1, ((hw v).1 _).2, ((hw' v).1 l).1, ((hw' v).1 l).2, hπ,
      steps_filter_map_partial_inv j ε ε' h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, rfl⟩ := projective_chain_estimate differential_membership_iff.normalForm g
    rw [hσ, ((hw' v).1 _).1, ((hw' v).1 _).2, ((hw v).1 l).1, ((hw v).1 l).2, hσ,
      steps_map_embedding j ε ε' h]
    exact ⟨rfl, rfl⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
