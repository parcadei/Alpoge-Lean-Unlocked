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

def tensor_coordinate_equiv (row : Bool) (a b : Bool → V) : Fin 4 → V :=
  ![a true, cond row b a false, b true, cond row a b false]

lemma prod_block_corners (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (block_corner_index row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, Fintype.prod_bool, block_corner_index] <;> ring

def marked_label_weight_1 (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma block_corner_action (row sd b c : Bool) (cut int : Bool → V) :
    marked_label_weight_1 row cut int (boolean_index_action (block_corner_index row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_marked_labels [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (marked_label_weight_1 row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : (Bool → V) × (Bool → V) => marked_label_weight_1 row p.1 p.2) ?_ _ _
    fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2
    ⟨fun u => (fun b => u (cond row (cond b 1 0) (cond b 3 2)),
    fun b => u (cond row (cond b 3 2) (cond b 1 0))), fun p => ?_, fun u => ?_⟩
  · cases row <;> ext b <;> cases b <;> rfl
  · funext i; fin_cases i <;> cases row <;> rfl

lemma sum_option_prod_equiv {A B : Type} [Fintype V] [Fintype A] [Fintype B]
    (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p o => o.elim p.1 fun q => p.2 q.1 q.2,
    fun z => (z none, fun a b => z (some (a, b))), fun _ => rfl,
    fun z => funext fun o => by cases o <;> rfl⟩ _ _ fun _ => rfl

lemma sum_restrict_supported_labels {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (PairedAnticommutationRelations : O → Prop)
    (h : card {o // PairedAnticommutationRelations o} = card M) : ∃ pow_100 : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ PairedAnticommutationRelations o → z o = 0) →
        ∑ z, f z = ∑ θ : M → V, f fun o => (pow_100 o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  let pow_100 : O → Option M := fun o => if hc : PairedAnticommutationRelations o then some (e ⟨o, hc⟩) else none
  refine ⟨pow_100, fun f hf => Eq.symm (Fintype.sum_of_injective (fun θ o => (pow_100 o).elim 0 θ)
    (fun θ θ' hθ => funext fun m => by simpa [pow_100, (e.symm m).2] using congrFun hθ (e.symm m))
    _ f (fun z hz => ?_) fun _ => rfl)⟩
  by_contra h0
  refine hz ⟨fun m => z (e.symm m), funext fun o => ?_⟩
  by_cases hc : PairedAnticommutationRelations o
  · simp [pow_100, hc]
  · simp [pow_100, hc, hf z h0 o hc]

lemma prod_sum_eq_sum_prod_of_unique {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') :
    ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  by_cases hz : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c₀, v₀, h₀⟩ := hz
    have hc (c v) (hc : c ≠ c₀) : Φ c v = 0 := by_contra fun h' => hc (h c c₀ v v₀ h' h₀)
    rw [Fintype.sum_eq_single c₀ fun c hc' => prod_eq_zero (mem_univ v₀) (hc c v₀ hc')]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c₀ fun c => hc c v
  · push_neg at hz
    simp [hz, zero_pow, Fintype.card_ne_zero]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool}
  {ψ : (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData}

def bounded_block_product_decomposition (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → BoundedLatticePairs l) → DifferentialHeightData) :
    Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → BoundedLatticePairs l) → DifferentialHeightData, (∀ sd, height_data_bound D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (block_corner_index row sd p.1) p.2) θ)

lemma bounded_block_product_decomposition.mono {s' : ℕ} (h : bounded_block_product_decomposition D j s row M ψ) (hs : s ≤ s') : bounded_block_product_decomposition D j s' row M ψ := by
  obtain ⟨B, hB, hψ⟩ := h
  exact ⟨B, fun sd => (hB sd).mono hs, hψ⟩

lemma bounded_block_product_decomposition.operator_family_lipschitz_bound (h : bounded_block_product_decomposition D j s row M ψ) :
    height_data_bound D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → BoundedLatticePairs l =>
      ψ fun v t => a (v, t) := by
  obtain ⟨B, hB, hψ⟩ := h
  refine ((height_data_bound.pol_100 (B := M) (height_data_bound.witt_filtration_finset_prod (J := Bool) fun sd => (hB sd).comp
    (t := fun y : Fin 4 × Fin 4 ⊕ M → BoundedLatticePairs l =>
      Sum.elim (fun p => y (.inl (block_corner_index row sd p.1, p.2))) fun m => y (.inr m))
    fun i => ?_)).mono (by simp)).congr fun a => hψ _
  rcases i with p | m <;> exact lattice_operation_condition.exists_complex_lattice_realization _

lemma bounded_block_product_decomposition.matrix_height_of_card_eight (h : height_data_bound D j s fun a : Fin 4 × Fin 4 → BoundedLatticePairs l => ψ fun v t => a (v, t))
    (hM : card M = 8) :
    bounded_block_product_decomposition D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  refine ⟨fun sd y => cond sd (algebraic_independent_of_adjoin_eq_top (∀ m, y (.inr m) = y (.inl (q.symm m))))
      (ψ (tensor_coordinate_equiv row (fun b t => y (.inl (b, t))) fun b t => y (.inr (q (b, t))))),
    fun sd => ?_, fun x => ?_⟩
  · cases sd
    · refine (h.comp (t := fun (y : Bool × Fin 4 ⊕ M → BoundedLatticePairs l) p =>
        tensor_coordinate_equiv row (fun b t => y (.inl (b, t))) (fun b t => y (.inr (q (b, t)))) p.1 p.2)
        fun i => ?_).mono (by omega)
      rcases i with ⟨v, t⟩
      fin_cases v <;> cases row <;> exact lattice_operation_condition.exists_complex_lattice_realization _
    · exact (height_data_bound.eq _ _).mono (by simp [hM])
  · simp [algebraic_independent_of_adjoin_eq_top, ← funext_iff]
    exact congrArg ψ (by funext v; fin_cases v <;> cases row <;> rfl)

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
  simp only [determinant_complexity_bound, lattice_pair_height_data, Fintype.prod_sum]
  simp_rw [sum_marked_labels row, prod_block_corners row, block_corner_action]
  rw [sum_option_prod_equiv]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => ?_
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

lemma height_data_reindex_1 (hB : ∀ v, height_data_bound D j s (B v)) (pow_100 : Option (Bool × Fin 5) → Option M)
    (row sd : Bool) :
    height_data_bound D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → BoundedLatticePairs l =>
      lattice_pair_height_data B row sd (fun p => a (.inl p)) fun o => (pow_100 o).elim 0 fun m => a (.inr m) := by
  refine ((height_data_bound.pol_100 (B := Fin 5) (height_data_bound.witt_filtration_finset_prod (J := Bool) fun b => (hB (block_corner_index row sd b)).comp
    (t := fun y : (Bool × Fin 4 ⊕ M) ⊕ Fin 5 → BoundedLatticePairs l =>
      complex_coordinate_components ((pow_100 none).elim 0 fun m => y (.inl (.inr m)))
      (fun t => y (.inl (.inl (b, t)))) fun c => if c = row then fun q => y (.inr q)
        else fun q => (pow_100 (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m)))
    fun i => ?_)).mono (by simp)).congr fun a => rfl
  rcases i with _ | (t | ⟨_ | _, q⟩) <;> cases row <;>
    first | exact lattice_operation_condition.exists_complex_lattice_realization _ | exact lattice_operation_condition.opt _ _

omit [Val] in
lemma label_zero_of_not_anticommuting {operator_relations_of_anticommutation : Fin 5 → Prop}
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ operator_relations_of_anticommutation q → y (some (.inr (!row, q))) = 0)
    {x z} (h : lattice_pair_height_data B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ operator_relations_of_anticommutation q) :
    z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (fun h' => hi (prod_eq_zero (mem_univ (!t)) h')) q hq
  cases row <;> cases t <;> simpa [complex_coordinate_components] using this

lemma bounded_block_product_decomposition.mat_100 (hB : ∀ v, height_data_bound D j s (B v)) (operator_relations_of_anticommutation : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ operator_relations_of_anticommutation q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, operator_relations_of_anticommutation p.2} = card M) :
    bounded_block_product_decomposition D j (5 * 2 ^ l + 2 * s) row M (determinant_complexity_bound B) := by
  obtain ⟨pow_100, hrd⟩ := sum_restrict_supported_labels (V := BoundedLatticePairs l) (K := DifferentialHeightData) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, operator_relations_of_anticommutation p.2) (by convert hM)
  refine ⟨_, fun sd => height_data_reindex_1 hB pow_100 row sd,
    fun x => (height_eq_sum_prod row x).trans (hrd _ fun z hz o hc => ?_)⟩
  rcases o with _ | ⟨t, q⟩
  · simp at hc
  · have hf : lattice_pair_height_data B row false (fun p => x (block_corner_index row false p.1) p.2) z ≠ 0 := fun h' =>
      hz (by simp [Fintype.prod_bool, h'])
    exact label_zero_of_not_anticommuting h0 hf t (by simpa using hc)

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
