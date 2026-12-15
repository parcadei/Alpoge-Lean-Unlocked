module

public import P.SubspaceDivisorData_M61141
public import P.ExistsSignLabeling_M17604
public import P.ExistsComplexLatticeRealization_M78957

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def tensor_coordinate_equiv (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma prod_block_corners (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (block_corner_index row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, block_corner_index] <;> ring

def marked_label_weight_1 (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma block_corner_action (row sd b c : Bool) (cut int : Bool → V) :
    marked_label_weight_1 row cut int (boolean_index_action (block_corner_index row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_marked_labels [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (marked_label_weight_1 row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => marked_label_weight_1 row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (boolean_index_action (block_corner_index row false !t) !row),
    fun sd => u (boolean_index_action (block_corner_index row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [block_corner_action]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma sum_option_prod_equiv {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma sum_restrict_supported_labels {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (PairedAnticommutationRelations : O → Prop)
    (h : card {o // PairedAnticommutationRelations o} = card M) : ∃ pow_100 : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ PairedAnticommutationRelations o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (pow_100 o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : PairedAnticommutationRelations o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : PairedAnticommutationRelations o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra eva_108
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : PairedAnticommutationRelations o
    · simp [c]
    · simp [c, hf z eva_108 o c]

lemma prod_sum_eq_sum_prod_of_unique {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have auxiliary_form_bound : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (auxiliary_form_bound c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => auxiliary_form_bound c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData}

def bounded_block_product_decomposition (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → BoundedLatticePairs l) → DifferentialHeightData, (∀ sd, height_data_bound D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (block_corner_index row sd p.1) p.2) θ)

lemma bounded_block_product_decomposition.mono {s' : ℕ} (h : bounded_block_product_decomposition D j s row M ψ) (hs : s ≤ s') : bounded_block_product_decomposition D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma bounded_block_product_decomposition.operator_family_lipschitz_bound (h : bounded_block_product_decomposition D j s row M ψ) :
    height_data_bound D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → BoundedLatticePairs l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (block_corner_index row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact lattice_operation_condition.exists_complex_lattice_realization _)
  exact ((height_data_bound.witt_filtration_finset_prod side).pol_100.mono (by simp)).congr fun a => h2 _

lemma bounded_block_product_decomposition.matrix_height_of_card_eight (h : height_data_bound D j s fun a : Fin 4 × Fin 4 → BoundedLatticePairs l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    bounded_block_product_decomposition D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    tensor_coordinate_equiv row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (algebraic_independent_of_adjoin_eq_top (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => lattice_operation_condition.exists_complex_lattice_realization _).mono (by omega)
    · exact (height_data_bound.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_indicator_eq_mul]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, tensor_coordinate_equiv, block_corner_index]

abbrev analytic_ideal_condition_1 := Option (Fin 4 ⊕ Bool × Fin 5)
def complex_coordinate_components {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : analytic_ideal_condition_1 → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def determinant_complexity_bound (B : Fin 4 → (analytic_ideal_condition_1 → BoundedLatticePairs l) → DifferentialHeightData) (x : Fin 4 → Fin 4 → BoundedLatticePairs l) : DifferentialHeightData :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → BoundedLatticePairs l, ∏ v, B v (complex_coordinate_components θ (x v) fun c => u (boolean_index_action v c))

def lattice_pair_height_data (B : Fin 4 → (analytic_ideal_condition_1 → BoundedLatticePairs l) → DifferentialHeightData) (row sd : Bool) (x : Bool × Fin 4 → BoundedLatticePairs l)
    (z : Option (Bool × Fin 5) → BoundedLatticePairs l) : DifferentialHeightData :=
  ∑ i : Fin 5 → BoundedLatticePairs l, ∏ b, B (block_corner_index row sd b)
    (complex_coordinate_components (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (analytic_ideal_condition_1 → BoundedLatticePairs l) → DifferentialHeightData}

omit [Val] in
lemma height_eq_sum_prod (row : Bool) (x : Fin 4 → Fin 4 → BoundedLatticePairs l) :
    determinant_complexity_bound B x = ∑ z, ∏ sd, lattice_pair_height_data B row sd (fun p => x (block_corner_index row sd p.1) p.2) z := by
  simp only [determinant_complexity_bound, sum_marked_labels row, prod_block_corners row, block_corner_action]
  exact (sum_option_prod_equiv _).trans (sum_congr rfl fun z _ => sum_pi_prod_eq_prod_sum fun sd (i : Fin 5 → BoundedLatticePairs l) =>
    ∏ b, B (block_corner_index row sd b) (complex_coordinate_components (z none) (x (block_corner_index row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma height_data_reindex_1 (hB : ∀ v, height_data_bound D j s (B v)) (pow_100 : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    height_data_bound D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → BoundedLatticePairs l =>
      lattice_pair_height_data B row sd (fun p => a (.inl p)) fun o => (pow_100 o).elim 0 fun m => a (.inr m) := by
  have differential_height_data_of_coordinates_2 := fun b => (hB (block_corner_index row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => complex_coordinate_components ((pow_100 none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (pow_100 (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact lattice_operation_condition.opt _ _
      · exact lattice_operation_condition.exists_complex_lattice_realization _
      · by_cases e : c = row <;> simp only [complex_coordinate_components, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [lattice_operation_condition.exists_complex_lattice_realization _, lattice_operation_condition.opt _ _])
  exact ((height_data_bound.witt_filtration_finset_prod differential_height_data_of_coordinates_2).pol_100.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma label_zero_of_not_anticommuting {operator_relations_of_anticommutation : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ operator_relations_of_anticommutation q → y (some (.inr (!row, q))) = 0)
    {x z} (h : lattice_pair_height_data B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ operator_relations_of_anticommutation q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [complex_coordinate_components] using this

lemma bounded_block_product_decomposition.mat_100 (hB : ∀ v, height_data_bound D j s (B v)) (operator_relations_of_anticommutation : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ operator_relations_of_anticommutation q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, operator_relations_of_anticommutation p.2} = card M) :
    bounded_block_product_decomposition D j (5 * 2 ^ l + 2 * s) row M (determinant_complexity_bound B) := by
  obtain ⟨pow_100, hrd⟩ := sum_restrict_supported_labels (V := BoundedLatticePairs l) (K := DifferentialHeightData) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, operator_relations_of_anticommutation p.2) (by convert hM)
  refine ⟨_, height_data_reindex_1 hB pow_100 row, fun x => ?_⟩
  rw [height_eq_sum_prod row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact label_zero_of_not_anticommuting h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
