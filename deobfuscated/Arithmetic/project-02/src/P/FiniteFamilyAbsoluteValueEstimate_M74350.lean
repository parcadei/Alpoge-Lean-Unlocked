import P.Core_M30414
import P.ExistsNearbyValueWithBoundedFinset_M57711

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val

open IntermediateFieldIndependence_2 FieldProduct
open scoped Classical

theorem finite_family_absolute_value_estimate : vanishing_bound_abs_value_comparison := by
  intro hC hO
  unfold place_sum_eq_residue_sum frame_uniformity
  intro k K _ _ _ _ X s b hb η hη
  obtain ⟨trace_bound_of_entry_bounds, -, -, hfin, h_loc_11950⟩ := hO k K X s b hb
  let F : k → Finset (Place_1 k K) := fun c => (hfin c).toFinset
  have hmem : ∀ c P, P ∈ F c ↔ P ∈ exists_nearby_value_with_bounded_finset X c := fun c P => (hfin c).mem_toFinset
  have hrs : ∀ c (f : K), (∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), X.exists_residue_specialization y f) =
      ∑ P ∈ F c, X.exists_residue_specialization P f := fun c f => finsum_mem_eq_finite_toFinset_sum (fun y => X.exists_residue_specialization y f) (hfin c)
  have h_loc_2005 : ∀ i, derivation_residue_set X (b i) η = ∑ P ∈ F (b i), X.exists_residue_specialization P η := fun i => hrs (b i) η
  have hdisj : ∀ i j, i ≠ j → Disjoint (F (b i)) (F (b j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hi hj
    rw [hmem] at hi hj
    exact hij (hb.inj ((((h_loc_11950 P).2 _ hi).2.1).symm.trans ((h_loc_11950 P).2 _ hj).2.1))
  let U : Finset (Place_1 k K) := Finset.univ.biUnion fun i => F (b i)
  have hU : ∀ f : K, ∑ P ∈ U, X.exists_residue_specialization P f = ∑ i, ∑ P ∈ F (b i), X.exists_residue_specialization P f :=
    fun f => Finset.sum_biUnion fun i _ j _ hij => hdisj i j hij
  have h_loc_22485 : ∀ P, P ∉ U → ∀ i, P ∉ exists_nearby_value_with_bounded_finset X (b i) := fun P hP i hi =>
    hP (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hmem _ _).mpr hi⟩)
  refine ⟨?_, ?_⟩
  · have h0 := sum_residues_eq_zero hC X η U fun P hP => residue_quotient_eq_zero X b hC hO hb hη P (h_loc_22485 P hP)
    rw [hU] at h0
    rw [Finset.sum_congr rfl fun i _ => h_loc_2005 i]
    exact h0
  · intro c hc
    have hcF : ∀ i, Disjoint (F c) (F (b i)) := by
      intro i
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [hmem] at h1 h2
      exact hc ⟨i, (((h_loc_11950 P).2 _ h2).2.1).symm.trans ((h_loc_11950 P).2 _ h1).2.1⟩
    have hdU : Disjoint (F c) U := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hcF i
    have h0 := sum_residues_eq_zero hC X (η / (X.x - algebraMap k K c)) (F c ∪ U) fun P hP => by
      rw [Finset.mem_union, not_or] at hP
      exact residue_div_eq_zero X b hC hO hb hη c P (fun h => hP.1 ((hmem _ _).mpr h)) (h_loc_22485 P hP.2)
    rw [Finset.sum_union hdU, hU] at h0
    have h1 : ∑ P ∈ F c, X.exists_residue_specialization P (η / (X.x - algebraMap k K c)) = ∑ P ∈ F c, P.val η :=
      Finset.sum_congr rfl fun P hP => residue_div_eq_value X b hC hO hb hη c hc P ((hmem _ _).mp hP)
    have h2 : ∀ i, ∑ P ∈ F (b i), X.exists_residue_specialization P (η / (X.x - algebraMap k K c)) =
        derivation_residue_set X (b i) η / (b i - c) := by
      intro i
      rw [h_loc_2005 i, Finset.sum_div]
      exact Finset.sum_congr rfl fun P hP =>
        residue_div_eq_residue_div X b hC hO hb hη c i (fun h => hc ⟨i, h.symm⟩) P ((hmem _ _).mp hP)
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i] at h0
    have wed_100 : (∑ᶠ (y : Place_1 k K) (_ : y.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K c)), y.val η) =
        ∑ P ∈ F c, P.val η := finsum_mem_eq_finite_toFinset_sum (fun y : Place_1 k K => y.val η) (hfin c)
    have hneg : ∀ i, derivation_residue_set X (b i) η / (c - b i) = -(derivation_residue_set X (b i) η / (b i - c)) := fun i => by
      rw [← neg_sub, div_neg]
    rw [wed_100, Finset.sum_congr rfl fun i _ => hneg i, Finset.sum_neg_distrib]
    linear_combination h0

end w_arith.ValuedFieldExtensions_5.Val
