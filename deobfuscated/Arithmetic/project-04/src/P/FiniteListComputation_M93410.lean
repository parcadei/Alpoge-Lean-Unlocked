import P.PrimeComputability_M57821

namespace w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

theorem affine_relation_mono {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : w_arith.SevenIndexConstraint ι V), a.AffineRelationSystem k → a.AffineRelationSystem k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem le_list_sum_of_mem : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (le_list_sum_of_mem l x hx).trans (Nat.le_add_left _ _)

theorem one_le_matrix_size {α : Type} : ∀ (x : BoundedLatticePairs α), 1 ≤ matrix_list_prod_bound x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ matrix_list_prod_bound x + matrix_list_prod_bound y
    have := one_le_matrix_size x
    omega
  | .inf x y => by
    show 1 ≤ matrix_list_prod_bound x + matrix_list_prod_bound y
    have := one_le_matrix_size x
    omega

theorem matrix_list_bound_append {α : Type} (x₀ : BoundedLatticePairs α) : ∀ (l : List (BoundedLatticePairs α)), ∀ x ∈ l, matrix_list_prod_bound x ≤ matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show matrix_list_prod_bound x ≤ matrix_list_prod_bound y + matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (matrix_list_bound_append x₀ l x hx).trans (Nat.le_add_left _ _)

theorem matrix_list_bound_cons {α : Type} (x₀ : BoundedLatticePairs α) : ∀ (l : List (BoundedLatticePairs α)), l.length ≤ matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ matrix_list_prod_bound y + matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs x₀ l)
    have h1 := matrix_list_bound_cons x₀ l
    have h2 := one_le_matrix_size y
    omega

theorem finite_list_computation : list_computability_condition_2 := by
  intro T hT k' hk r hr
  have h_loc_23798 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have h_loc_19076 : (r.K T.o).box_parametrization_principle (w_arith.SevenIndexConstraint.AffineRelationSystem T.k) := BoundedLatticePairs.box_parametrization_principle.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have h_loc_18311 : (BoundedLatticePairs.fold_lattice_pairs (BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ)))).box_parametrization_principle (w_arith.SevenIndexConstraint.AffineRelationSystem T.k) := h_loc_19076
  have hKs := (BoundedLatticePairs.box_principle_fold _ _ _).1 h_loc_18311
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have log_height_le_of_size_bound : matrix_list_prod_bound (r.K T.o) ≤ T.k :=
    (le_list_sum_of_mem _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : matrix_list_prod_bound (BoundedLatticePairs.fold_lattice_pairs (BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := log_height_le_of_size_bound
  refine ⟨BoundedLatticePairs.box_parametrization_principle.mono (affine_relation_mono hk) hS, BoundedLatticePairs.box_parametrization_principle.mono (affine_relation_mono hk) h_loc_19076, log_height_le_of_size_bound, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := matrix_list_bound_cons (BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.box_parametrization_principle (w_arith.SevenIndexConstraint.AffineRelationSystem T.k) ∧
        (BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ)) : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)).box_parametrization_principle (w_arith.SevenIndexConstraint.AffineRelationSystem T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], BoundedLatticePairs.box_parametrization_principle.mono (affine_relation_mono hk) hw'.1, ?_, ?_⟩
    · have h1 := matrix_list_bound_append (BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.c r.ω r.γ)) _ _ hmem
      have h2 : matrix_list_prod_bound f.P ≤ matrix_list_prod_bound (f.P ⊓ BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (matrix_list_prod_bound f.P) (matrix_list_prod_bound (BoundedLatticePairs.atom (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans h_loc_23798⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end w_arith.E.PrimeListAlgorithms.InseparableResidueComparison
