module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

variable {K : Type} [Field K] {r k : ℕ}

private def coordinate_partition_condition (a : Fin r → K) (P : Finset (Finset (Fin r))) : Prop :=
  (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I

private def unit_relation_locus (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (I : Finset (Fin r)) : Set (Fin r → K) :=
  {ρ | ∃ n : Fin k → ℤ, finite_family_additive_condition (fun j => a j * (prod_units_zpow (β j) n : K)) I ∧
    ρ = normalized_unit_products β I (j₀ I) n}

private theorem prod_units_zpow_div (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    prod_units_zpow γ n / prod_units_zpow δ n = ∏ i, (γ i / δ i) ^ n i := by
  simp only [prod_units_zpow, div_zpow, Finset.prod_div_distrib]

private theorem equivalent_iff_unit_ratios_eq (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) :
    normalized_unit_products β I j₀ n = normalized_unit_products β I j₀ n' ↔ ∀ j ∈ I,
      prod_units_zpow (β j) n / prod_units_zpow (β j₀) n =
        prod_units_zpow (β j) n' / prod_units_zpow (β j₀) n' := by
  constructor
  · intro h j hj
    have hj' := congrFun h j
    simp only [normalized_unit_products, hj, ↓reduceIte] at hj'
    exact Units.ext hj'
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simp only [normalized_unit_products, hj, h j hj, ↓reduceIte]
    · simp only [normalized_unit_products, hj, ↓reduceIte]

private theorem block_sum_zero_of_equal_ratios (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) (h : normalized_unit_products β I j₀ n = normalized_unit_products β I j₀ n')
    (h0 : ∑ j ∈ I, a j * (prod_units_zpow (β j) n' : K) = 0) :
    ∑ j ∈ I, a j * (prod_units_zpow (β j) n : K) = 0 := by
  rw [equivalent_iff_unit_ratios_eq] at h
  have key : ∀ j ∈ I, prod_units_zpow (β j) n =
      prod_units_zpow (β j₀) n / prod_units_zpow (β j₀) n' * prod_units_zpow (β j) n' := by
    intro j hj
    have hq := h j hj
    calc prod_units_zpow (β j) n
        = prod_units_zpow (β j) n / prod_units_zpow (β j₀) n * prod_units_zpow (β j₀) n :=
          (div_mul_cancel _ _).symm
      _ = prod_units_zpow (β j) n' / prod_units_zpow (β j₀) n' * prod_units_zpow (β j₀) n := by rw [hq]
      _ = prod_units_zpow (β j₀) n / prod_units_zpow (β j₀) n' * prod_units_zpow (β j) n' := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  calc ∑ j ∈ I, a j * (prod_units_zpow (β j) n : K)
      = ∑ j ∈ I, ((prod_units_zpow (β j₀) n / prod_units_zpow (β j₀) n' : Kˣ) : K) *
          (a j * (prod_units_zpow (β j) n' : K)) :=
        Finset.sum_congr rfl fun j hj => by rw [key j hj, Units.val_mul]; ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

private theorem fourier_sum_zero_of_partition (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (P : Finset (Finset (Fin r))) (n : Fin k → ℤ) (hP : coordinate_partition_condition a P)
    (hI : ∀ I ∈ P, ∑ j ∈ I, a j * (prod_units_zpow (β j) n : K) = 0) : torus_fourier_sum a β n = 0 := by
  unfold torus_fourier_sum
  rw [← Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) ?_]
  · rw [Finset.sum_biUnion fun I hI J blo_104 eva_108 => hP.1 I hI J blo_104 eva_108]
    exact Finset.sum_eq_zero fun I hIP => hI I hIP
  · intro j _ hj
    by_contra eva_108
    have ha : a j ≠ 0 := fun h => eva_108 (by simp [h])
    obtain ⟨I, hIP, h_le_1637⟩ := hP.2 j ha
    exact hj (Finset.mem_biUnion.2 ⟨I, hIP, h_le_1637⟩)

private theorem finite_block_ratios [NumberField K] (h_loc_22355 : number_field_polynomial_size_condition)
    (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r)
    (degree_budget : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) (I : Finset (Fin r)) :
    (unit_relation_locus a β j₀ I).Finite := by
  by_cases hI : I.Nonempty
  · exact h_loc_22355 K r k a β I (j₀ I) (degree_budget I hI)
  · refine Set.finite_empty.subset ?_
    rintro ρ ⟨n, h_cont_63, -⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hcard := h_cont_63.1
    simp [hI] at hcard

private theorem lattice_condition_empty : lattice_set_condition (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem ratio_fiber_structure (h_loc_19445 : lattice_solution_set_closure) (a : Fin r → K)
    (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r) (P : Finset (Finset (Fin r)))
    (ρ : ∀ I : P, unit_relation_locus a β j₀ I) :
    lattice_set_condition {n | coordinate_partition_condition a P ∧
      ∀ I : P, normalized_unit_products β I (j₀ I) n = (ρ I : Fin r → K)} := by
  by_cases hP : coordinate_partition_condition a P
  · have hmem : ∀ I : P, ∃ n : Fin k → ℤ,
        finite_family_additive_condition (fun j => a j * (prod_units_zpow (β j) n : K)) I ∧
          (ρ I : Fin r → K) = normalized_unit_products β I (j₀ I) n := fun I => (ρ I).2
    choose n' hn' using hmem
    have h_loc_4613 : {n | coordinate_partition_condition a P ∧
        ∀ I : P, normalized_unit_products β I (j₀ I) n = (ρ I : Fin r → K)} =
        ⋂ I : P, ⋂ j : (I : Finset (Fin r)), {n : Fin k → ℤ | ∀ _l : Fin 1,
          ∏ i, (β j i / β (j₀ I) i) ^ n i =
            prod_units_zpow (β j) (n' I) / prod_units_zpow (β (j₀ I)) (n' I)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hP, true_and]
      refine forall_congr' fun I => ?_
      rw [(hn' I).2, equivalent_iff_unit_ratios_eq]
      constructor
      · intro h j _
        rw [← prod_units_zpow_div]
        exact h j j.2
      · intro h j hj
        have hj' := h ⟨j, hj⟩ 0
        rwa [← prod_units_zpow_div] at hj'
    rw [h_loc_4613]
    exact h_loc_19445.2.2 k _ _ fun I => h_loc_19445.2.2 k _ _ fun j =>
      h_loc_19445.1 Kˣ k 1 (fun _ i => β j i / β (j₀ I) i)
        (fun _ => prod_units_zpow (β j) (n' I) / prod_units_zpow (β (j₀ I)) (n' I))
  · convert (lattice_condition_empty : lattice_set_condition (∅ : Set (Fin k → ℤ)))
    ext n
    simp [hP]

private theorem fourier_zero_set_structure [NumberField K] (h_loc_17346 : number_field_coordinate_condition)
    (h_loc_22355 : number_field_polynomial_size_condition) (h_loc_19445 : lattice_solution_set_closure) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (degree_budget : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) :
    lattice_set_condition {n | torus_fourier_sum a β n = 0} := by
  have : ∀ I, Finite (unit_relation_locus a β j₀ I) := fun I =>
    (finite_block_ratios h_loc_22355 a β j₀ degree_budget I).to_subtype
  have h_loc_4613 : {n | torus_fourier_sum a β n = 0} =
      ⋃ x : Σ P : Finset (Finset (Fin r)), ∀ I : P, unit_relation_locus a β j₀ I,
        {n | coordinate_partition_condition a x.1 ∧ ∀ I : x.1, normalized_unit_products β I (j₀ I) n = (x.2 I : Fin r → K)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hn
      obtain ⟨P, stable_subspace_of_commuting_span, hdisj, hcov⟩ :=
        h_loc_17346 K (Fin r) (fun j => a j * (prod_units_zpow (β j) n : K)) hn
      exact ⟨⟨P, fun I => ⟨normalized_unit_products β I (j₀ I) n, n, stable_subspace_of_commuting_span I I.2, rfl⟩⟩,
        ⟨hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _))⟩, fun I => rfl⟩
    · rintro ⟨⟨P, ρ⟩, hP, hρ⟩
      refine fourier_sum_zero_of_partition a β P n hP fun I hI => ?_
      obtain ⟨n', h_cont_63, hn'⟩ := (ρ ⟨I, hI⟩).2
      exact block_sum_zero_of_equal_ratios a β I (j₀ I) n n' ((hρ ⟨I, hI⟩).trans hn') h_cont_63.2.2.1
  rw [h_loc_4613]
  exact h_loc_19445.2.1 k _ _ fun x => ratio_fiber_structure h_loc_19445 a β j₀ x.1 x.2

theorem number_field_multivariate_estimate_4 : torus_zero_set_condition_of_coordinate_bounds := by
  intro h_loc_17346 h_loc_22355 h_loc_19445 K _ _ r k a β
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · have h_loc_4613 : {n : Fin k → ℤ | torus_fourier_sum a β n = 0} = Set.univ := by
      ext n
      simp [torus_fourier_sum]
    rw [h_loc_4613]
    exact ⟨1, fun _ => 0, fun _ => ⊤, by ext; simp⟩
  · classical
    exact fourier_zero_set_structure h_loc_17346 h_loc_22355 h_loc_19445 a β
      (fun I => if h : I.Nonempty then I.min' h else Classical.arbitrary _)
      fun I hI => by simp only [hI, ↓reduceDIte]; exact Finset.min'_mem _ _

end w_arith.Roth_1.Subspace_1
