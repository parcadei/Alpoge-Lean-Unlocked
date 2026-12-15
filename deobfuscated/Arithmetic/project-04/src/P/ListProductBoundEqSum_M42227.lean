import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem pair_condition_iff {α : Type} (q : α → Prop) (a b : BoundedLatticePairs α) : (a ⊓ b).box_parametrization_principle q ↔ a.box_parametrization_principle q ∧ b.box_parametrization_principle q := Iff.rfl

theorem bind_size_le_mul {α β : Type} (g : α → BoundedLatticePairs β) (c : ℕ) (hg : ∀ a, matrix_list_prod_bound (g a) ≤ c) (x : BoundedLatticePairs α) :
    matrix_list_prod_bound (x.is_homogeneous_bind_bihomogeneous g) ≤ c * matrix_list_prod_bound x := by
  induction x with
  | atom a => simpa [BoundedLatticePairs.is_homogeneous_bind_bihomogeneous, matrix_list_prod_bound] using hg a
  | sup x y ih ih' =>
    simp only [BoundedLatticePairs.is_homogeneous_bind_bihomogeneous, matrix_list_prod_bound]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [BoundedLatticePairs.is_homogeneous_bind_bihomogeneous, matrix_list_prod_bound]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem list_product_bound_eq_sum {α : Type} (x₀ : BoundedLatticePairs α) : ∀ l : List (BoundedLatticePairs α), matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs x₀ l) = matrix_list_prod_bound x₀ + (l.map matrix_list_prod_bound).sum
  | [] => by simp [BoundedLatticePairs.fold_lattice_pairs]
  | a :: l => by
    have ih := list_product_bound_eq_sum x₀ l
    simp only [BoundedLatticePairs.fold_lattice_pairs] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, matrix_list_prod_bound, ih]
    omega

theorem combine_lattice_pairs_eq_sum {α : Type} (x₀ : BoundedLatticePairs α) : ∀ l : List (BoundedLatticePairs α), matrix_list_prod_bound (BoundedLatticePairs.combine_lattice_pairs x₀ l) = matrix_list_prod_bound x₀ + (l.map matrix_list_prod_bound).sum
  | [] => by simp [BoundedLatticePairs.combine_lattice_pairs]
  | a :: l => by
    have ih := combine_lattice_pairs_eq_sum x₀ l
    simp only [BoundedLatticePairs.combine_lattice_pairs] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, matrix_list_prod_bound, ih]
    omega

theorem mapped_lattice_pairs_bound {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => BoundedLatticePairs.atom (f b)).map matrix_list_prod_bound).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, mapped_lattice_pairs_bound f l, matrix_list_prod_bound]
    omega

section RationalUltrascale
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : RationalUltrascale) {V : Type} [Zero V]

theorem generator_list_size_le : matrix_list_prod_bound (G.RationalUltrascale.M dep s : BoundedLatticePairs (G.WeightedResidueData dep V)) ≤ 2 * max (Fintype.card (G.FilteredNilpotentGenerators dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.FilteredNilpotentGenerators dep))
  rw [Finset.card_univ] at hlen
  unfold G.RationalUltrascale.M
  split
  · simp only [matrix_list_prod_bound]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [combine_lattice_pairs_eq_sum, List.map_map]
    have h_loc_24996 : (matrix_list_prod_bound ∘ G.RationalUltrascale.generator_lattice_pairs dep s (V := V) : G.FilteredNilpotentGenerators dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [h_loc_24996, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : matrix_list_prod_bound (G.RationalUltrascale.generator_lattice_pairs dep s β : BoundedLatticePairs (G.WeightedResidueData dep V)) = 2 := rfl
    rw [h2]
    omega

theorem atlas_list_size_le : matrix_list_prod_bound (G.RationalUltrascale.Pol_101 dep s : BoundedLatticePairs (G.WeightedResidueData dep V)) =
    matrix_list_prod_bound (G.RationalUltrascale.M dep s : BoundedLatticePairs (G.WeightedResidueData dep V)) + 1 + Fintype.card (G.FilteredNilpotentGenerators dep) := by
  have h := list_product_bound_eq_sum (BoundedLatticePairs.atom (G.RationalUltrascale.mat_100 dep s 1 1 : G.WeightedResidueData dep V))
    ((Finset.univ : Finset (G.FilteredNilpotentGenerators dep)).toList.map fun β => BoundedLatticePairs.atom (G.RationalUltrascale.compact_chart_density_gluing dep β (s.A + s.ε * s.N)))
  rw [mapped_lattice_pairs_bound, Finset.length_toList, Finset.card_univ] at h
  show matrix_list_prod_bound (G.RationalUltrascale.M dep s : BoundedLatticePairs (G.WeightedResidueData dep V)) + matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs _ _) = _
  rw [h]
  simp only [matrix_list_prod_bound]
  omega

theorem constraint_list_size_eq (a : w_arith.SevenIndexConstraint ι V) : matrix_list_prod_bound (G.RationalUltrascale.S dep s a) =
    matrix_list_prod_bound (G.RationalUltrascale.M dep s : BoundedLatticePairs (G.WeightedResidueData dep V)) + 1 + matrix_list_prod_bound (G.RationalUltrascale.Pol_101 dep s : BoundedLatticePairs (G.WeightedResidueData dep V)) := by
  cases a <;> rfl

theorem constraint_list_size_le (a : w_arith.SevenIndexConstraint ι V) :
    matrix_list_prod_bound (G.RationalUltrascale.S dep s a) ≤ 5 * max (Fintype.card (G.FilteredNilpotentGenerators dep)) 1 + 2 := by
  rw [constraint_list_size_eq, atlas_list_size_le]
  have h1 := generator_list_size_le dep s (V := V)
  have h2 : Fintype.card (G.FilteredNilpotentGenerators dep) ≤ max (Fintype.card (G.FilteredNilpotentGenerators dep)) 1 := le_max_left _ _
  omega

theorem card_filtered_generators_le_1 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.FilteredNilpotentGenerators dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.FilteredNilpotentGenerators dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.FilteredNilpotentGenerators dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc

end RationalUltrascale

theorem finite_residue_principle_1 : finite_list_condition := by
  intro T s m h b x
  have hk := h.wf.card
  have h_loc_11788 : Fintype.card (G.FilteredNilpotentGenerators T.dep) ≤ m ^ 2 := by
    have h1 := card_filtered_generators_le_1 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have par_101 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : w_arith.SevenIndexConstraint T.ι T.V,
      matrix_list_prod_bound (G.RationalUltrascale.S (V := WittCoordinateLift T) T.dep s (G.map_weierstrass_point (fun v => ((v, b) : WittCoordinateLift T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := constraint_list_size_le (V := WittCoordinateLift T) T.dep s (G.map_weierstrass_point (fun v => ((v, b) : WittCoordinateLift T)) a)
    have h4 : max (Fintype.card (G.FilteredNilpotentGenerators T.dep)) 1 ≤ m ^ 2 := max_le h_loc_11788 par_101
    generalize m ^ 2 = M at *
    omega
  exact bind_size_le_mul _ _ hS x

theorem modular_counting_principle : list_support_condition_1 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold w_arith.WeightedFiniteSupport.K at hK
  rw [BoundedLatticePairs.box_principle_fold] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold w_arith.WeightedFiniteSupport.K
    rw [list_product_bound_eq_sum, List.map_map]
    rfl
  · have hf' := (pair_condition_iff _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((BoundedLatticePairs.atom_satisfies_iff _ _).1 hf'.2).1⟩

end w_arith.E.PrimeListAlgorithms
