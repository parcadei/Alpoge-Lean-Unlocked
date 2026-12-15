import P.TransformMemWeightedSubmodule_M62678
import P.MemBinaryPadicWeightFiltrationOfLe_M64377
import P.WittConditionOfPrimePowerWeights_M39091
import P.ExistsNonzeroIntegerSpecialization_M38878
import P.WeightMapDomain_M04260

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable exists_integral_lift_of_integer weighted_degree hom augmented_polynomial_family augmented_witt_lift padic_polynomial_transform_1 augmented_relation determinant_equations_of_special_linear)

namespace is_polynomial_composition

def map_relation_term_1 {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : RelationTerm fun _ : κ' => n) : RelationTerm fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem relation_term_map_injective {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (map_relation_term_1 n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [map_relation_term_1, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem weight_rename_of_proportional {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : Mat_100 fun _ : κ' => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.mapDomain (map_relation_term_1 n e) a) = finrank_adjoin_le_card_of_galois_labels p 1 a := by
  unfold finrank_adjoin_le_card_of_galois_labels
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

theorem rename_mem_weight_filtration_of_injective_1 {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : Pol_101 K fun _ : κ' => n}
    (hF : F ∈ weighted_polynomial_submodule_1 p (fun _ : κ' => n) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ' => n) K 1 k) :
    rename (map_relation_term_1 n e) F ∈ weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff] at h1
  rw [weight_filtration_1, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff, support_rename_of_injective (relation_term_map_injective n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 _
    rw [weight_rename_of_proportional]
    exact h1 hb
  · rw [weight_filtration_1, mem_restrictSupport_iff, support_rename_of_injective (relation_term_map_injective n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show finrank_adjoin_le_card_of_galois_labels p 1 _ ≤ k
    rw [weight_rename_of_proportional]
    exact h2 hb

theorem associated_submodule_comp_le {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    associated_submodule_2 p K n k (r ∘ e) ≤ associated_submodule_2 p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (map_relation_term_1 n e) F, rename_mem_weight_filtration_of_injective_1 p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem weighted_coordinate_hom {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (weighted_degree w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, weighted_degree, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X,
      Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem augmented_witt_lift_empty {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (witt_vector_ring p)) (E : κ → ℕ) (x : base_or_paired_fiber_index Empty Unit s) :
    augmented_witt_lift (s := s) p n k τ (fun i => i.elim) (indexed_variable_family u) x =
      lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [augmented_witt_lift, lift_witt_polynomials, relativeLogHeight_1, augmented_polynomial_family, indexed_variable_family, weighted_coordinate_hom]

theorem indexed_atlas_unit_apply {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    padic_polynomial_transform_1 p n (indexed_variable_family u) (fun j _ => g j) j () = indexed_padic_atlas p n u g j () := by
  simp [padic_polynomial_transform_1, indexed_padic_atlas, indexed_variable_family]

theorem indexed_polynomial_unit_apply {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    augmented_relation (ι := ι) (s := s) p n (fun j _ => g j) j () =
        indexed_padic_atlas p n (block_coordinate_index_1 (ι := ι) s) g j () := by
  simp [augmented_relation, indexed_padic_atlas, block_coordinate_index_1]

end is_polynomial_composition

open is_polynomial_composition in
theorem polynomial_composition : is_polynomial_composition := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := w_arith.E.finsupp_integer_weight_compatibility.extension_height_bound w_arith.E.finsupp_integer_weight_compatibility.polynomial_relation_property_holds w_arith.E.finsupp_integer_weight_compatibility.polynomial_presentation_2
    w_arith.E.finsupp_integer_weight_compatibility.polynomial_degree_condition_holds_10 ι Empty Unit n s k hn hnk τ (fun i => i.elim) (indexed_variable_family u)
        (fun j _ => g j) p hτ j hj ()
    (by simpa [indexed_variable_family] using hk) hg A hA
  rw [indexed_atlas_unit_apply] at h1 h2
  rw [indexed_polynomial_unit_apply] at h2
  refine ⟨h1, ?_⟩
  have hr : augmented_witt_lift (s := s) p n k τ (fun i => i.elim) (indexed_variable_family u) =
      lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (augmented_witt_lift_empty p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ)
      (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := associated_submodule_comp_le p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (w_arith.E.finsupp_integer_weight_compatibility.trace_projected_ad_mul_ad k)
      (lift_witt_polynomials p n (relativeLogHeight_1 n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
