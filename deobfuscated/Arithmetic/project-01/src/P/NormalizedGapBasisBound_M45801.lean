import P.Cone_M38970

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix ComplexTorusAction

namespace ideal_class_condition

variable {g k r m : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ}

noncomputable def theta_coordinate_products (X : ComplexTorusAction g k Γ) (r : ℕ) (b : FiniteRelationWitnesses (Fin g) (r * k)) : V (Fin g) → ℂ :=
  open Classical in if subgroup_level_condition X.lattice r (exists_coordinate_slice_degree_lt_three b) then exists_torsion_scalar_translate X.Ω r (exists_coordinate_slice_degree_lt_three b) else 0

theorem theta_products_period_condition (hr : Even r) (b : FiniteRelationWitnesses (Fin g) (r * k)) :
    period_function_condition_1 X.Ω X.lattice (r ^ 2) (theta_coordinate_products X r b) := by
  unfold theta_coordinate_products
  split_ifs with h
  · exact period_condition_torsion_translate hr h
  · exact (theta_function_space X.Ω X.lattice (r ^ 2)).zero_mem

theorem theta_products_span (r₀ : r ≠ 0) (hr : Even r) (F : theta_function_space X.Ω X.lattice (r ^ 2)) :
    ∃ c : FiniteRelationWitnesses (Fin g) (r * k) → ℂ, F = ∑ b, c b • (⟨theta_coordinate_products X r b, theta_products_period_condition hr b⟩ : theta_function_space _ _ _) := by
  obtain ⟨c, hc, sum, -⟩ := exists_even_period_witnesses r₀ hr F.2
  refine ⟨c, Subtype.ext (sum.trans ?_)⟩
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Submodule.coe_smul]
  show _ = c b • theta_coordinate_products X r b
  unfold theta_coordinate_products
  split_ifs with d
  · rfl
  · rw [hc b d, zero_smul, zero_smul]

theorem normalized_gap_basis_bound (r₀ : r ≠ 0) (hr : Even r) (x : V (Fin g)) :
    ∃ F, period_function_condition_1 X.Ω X.lattice (r ^ 2) F ∧ F x ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero X.exi_130 hr r₀ ((r : ℝ) • x))
  let w : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ))
  let t : auxiliary_index_type (Fin g) := (r : ℚ)⁻¹ • lattice_pair_index_1 w
  have ht : subgroup_level_condition X.lattice r t := fun l hl => by
    obtain ⟨z, hz⟩ := exists_integer_substitution (lattice_pair_index_mem w) (X.le hl)
    refine ⟨z, ?_⟩
    rw [← hz, ← auxiliary_substitution_nsmul_left, nsmul_inv_smul r₀]
  have h_loc_10859 : chain_of_injective_reindexing t = field_range_le_of_ratios_generate b := by
    ext i <;> simp [t, w, chain_of_injective_reindexing, field_range_le_of_ratios_generate, lattice_pair_index_1, div_eq_inv_mul]
  refine ⟨exists_torsion_scalar_translate X.Ω r t, period_condition_torsion_translate hr ht, ?_⟩
  rw [exists_torsion_scalar_translate, h_loc_10859]
  rwa [generic_point_eq_orbit_eval X.exi_130] at hb

theorem theta_span_action {ρ : Γ →* AddMonoid.End (theta_function_space X.Ω X.lattice (r ^ 2))}
    (hρ : ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F) {ι : Type} [Fintype ι]
    {G : ι → theta_function_space X.Ω X.lattice (r ^ 2)} (hG : ∀ F, ∃ c : ι → ℂ, F = ∑ i, c i • G i) (σ : Γ)
    (F : theta_function_space X.Ω X.lattice (r ^ 2)) : ∃ c : ι → ℂ, F = ∑ i, c i • ρ σ (G i) := by
  obtain ⟨c, hc⟩ := hG (ρ σ⁻¹ F)
  refine ⟨fun i => σ.1 (c i), ?_⟩
  have e : F = ρ σ (ρ σ⁻¹ F) := by
    change F = (ρ σ * ρ σ⁻¹) F
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [e, hc, map_sum]
  simp only [hρ]

variable {σ : Γ} {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ}

theorem theta_embedding_change_of_coordinates (E : Pro_100 f Λ) (hΛ : ∀ a, eve_101 X.Ω a ∈ Λ ↔ a ∈ X.period_subgroup_locus)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (eve_101 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, period_function_condition_1 X.Ω X.lattice (16 ^ 2) (ψ j)) (hψ' : ∀ j, period_function_condition_1 X.Ω X.lattice (16 ^ 2) (ψ' j))
    (h_loc_12373 : ∀ j, galois_period_compatibility σ.1 (X.action σ) (ψ j) (ψ' j)) (r₀ : r ≠ 0) (hr : Even r) (a : V (Fin g)) :
    ∃ u, (∃ c : ℂ, (fun j => σ.1 (ψ j a)) = c • (ψ' · u)) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
      period_function_condition_1 X.Ω X.lattice (r ^ 2) F → period_function_condition_1 X.Ω X.lattice (r ^ 2) F' →
        galois_period_compatibility σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' u := by
  obtain ⟨ρ, h_loc_19357, hρ⟩ := X.exists_equivariant_period_action r₀ hr
  let G : FiniteRelationWitnesses (Fin g) (r * k) → theta_function_space X.Ω X.lattice (r ^ 2) := fun b => ⟨theta_coordinate_products X r b, theta_products_period_condition hr b⟩
  have span : ∀ F, ∃ c : FiniteRelationWitnesses (Fin g) (r * k) → ℂ, F = ∑ b, c b • G b := theta_products_span r₀ hr
  have h_loc_10679 := theta_span_action hρ span σ
  have val {ι : Type} [Fintype ι] {H : theta_function_space X.Ω X.lattice (r ^ 2)} {c : ι → ℂ}
      {K : ι → theta_function_space X.Ω X.lattice (r ^ 2)} (h : H = ∑ i, c i • K i) (x : V (Fin g)) :
      H.1 x = ∑ i, c i * (K i).1 x := by
    rw [h, Submodule.coe_sum]
    simp [Finset.sum_apply]
  have ne' : ∀ x, ∃ b, (ρ σ (G b)).1 x ≠ 0 := fun x => by
    obtain ⟨F, hF, ThetaLevelHypotheses⟩ := normalized_gap_basis_bound r₀ hr x
    obtain ⟨c, hc⟩ := h_loc_10679 ⟨F, hF⟩
    by_contra! h
    exact ThetaLevelHypotheses (by simpa [h] using val hc x)
  obtain ⟨b₀, hb₀⟩ : ∃ b, (G b).1 a ≠ 0 := by
    obtain ⟨F, hF, ThetaLevelHypotheses⟩ := normalized_gap_basis_bound r₀ hr a
    obtain ⟨c, hc⟩ := span ⟨F, hF⟩
    by_contra! h
    exact ThetaLevelHypotheses (by simpa [h] using val hc a)
  obtain ⟨u, c, hc⟩ := cone_condition_of_prime_windows (Φ := fun b => (G b).1) (Φ' := fun b => (ρ σ (G b)).1) E hΛ hκ hD hC hψ hψ' h_loc_12373
    (fun b => (G b).2) (fun b => (ρ σ (G b)).2) (fun b => h_loc_19357 σ (G b)) ne' a
  obtain ⟨j₀, degree_budget⟩ : ∃ j, ψ j a ≠ 0 := by
    obtain ⟨κ, infinite_place_bounds_1, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (eve_101 X.Ω a))
    refine ⟨j, ?_⟩
    rw [show ψ j a = (κ • f (eve_101 X.Ω a)) j from congrFun e j, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero infinite_place_bounds_1 hj
  have h_ne_zero_384 : σ.1 (ψ j₀ a) ≠ 0 := by simpa using degree_budget
  have index_permutation : σ.1 ((G b₀).1 a) ≠ 0 := by simpa using hb₀
  refine ⟨u, ⟨c * (ρ σ (G b₀)).1 u / σ.1 ((G b₀).1 a), funext fun j => ?_⟩, c * ψ' j₀ u / σ.1 (ψ j₀ a), ?_,
    fun F F' hF hF' cF => ?_⟩
  · have := hc j b₀
    rw [map_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  · intro o
    have := hc j₀ b₀
    rw [map_mul] at this
    rcases div_eq_zero_iff.1 o with o | o
    · exact mul_ne_zero h_ne_zero_384 index_permutation (by rw [this, ← mul_assoc, o, zero_mul])
    · exact h_ne_zero_384 o
  · obtain ⟨d, hd⟩ := span ⟨F, hF⟩
    have e₁ : F' = (ρ σ ⟨F, hF⟩).1 := field_eq_of_generators hF' (ρ σ ⟨F, hF⟩).2 cF (h_loc_19357 σ ⟨F, hF⟩)
    have e₂ : ρ σ ⟨F, hF⟩ = ∑ b, σ.1 (d b) • ρ σ (G b) := by
      rw [hd, map_sum]
      simp only [hρ]
    rw [e₁, val e₂ u, show F a = _ from val hd a, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hc j₀ b
    rw [map_mul] at this
    rw [map_mul]
    field_simp
    linear_combination σ.1 (d b) * this

end ideal_class_condition

open ideal_class_condition in
theorem differential_of_matrix_submodule : lattice_span_and_projective_evaluation → ideal_class_condition := by
  intro hE g k Γ X σ a
  obtain ⟨m, ψ, f, Λ, span, E, hΛ, hκ⟩ := hE g k Γ X
  obtain ⟨ρ, h_loc_19357, hρ⟩ := X.exists_equivariant_period_action (r := 16) (by norm_num) (by decide)
  have mem (j) : ψ j ∈ theta_function_space X.Ω X.lattice (16 ^ 2) := by
    rw [← span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Ψ : Fin m → theta_function_space X.Ω X.lattice (16 ^ 2) := fun j => ⟨ψ j, mem j⟩
  have h_exists_109 : ∀ F, ∃ c : Fin m → ℂ, F = ∑ j, c j • Ψ j := fun F => by
    have : F.1 ∈ Submodule.span ℂ (Set.range ψ) := by
      rw [span]
      exact F.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨c, Subtype.ext (by rw [Submodule.coe_sum]; simpa [Ψ] using hc.symm)⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin m) ℂ, ∀ x, (fun j => (ρ σ (Ψ j)).1 x) = D *ᵥ (ψ · x) := by
    choose D hD using fun j => h_exists_109 (ρ σ (Ψ j))
    refine ⟨Matrix.of D, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : theta_function_space X.Ω X.lattice (16 ^ 2) => F.1 x) (hD j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin m) ℂ, ∀ x, (ψ · x) = C *ᵥ (fun j => (ρ σ (Ψ j)).1 x) := by
    choose C hC using fun j => theta_span_action hρ h_exists_109 σ (Ψ j)
    refine ⟨Matrix.of C, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : theta_function_space X.Ω X.lattice (16 ^ 2) => F.1 x) (hC j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  have step (r : ℕ) (r₀ : r ≠ 0) (hr : Even r) := theta_embedding_change_of_coordinates (ψ' := fun j => (ρ σ (Ψ j)).1) E hΛ hκ hD hC
    mem (fun j => (ρ σ (Ψ j)).2) (fun j => h_loc_19357 σ (Ψ j)) r₀ hr a
  obtain ⟨u₀, ⟨c₀, hc₀⟩, -⟩ := step 2 two_ne_zero even_two
  refine ⟨u₀, fun r r₀ hr => ?_⟩
  obtain ⟨u, ⟨c, hc⟩, κ, infinite_place_bounds_1, h_loc_12557⟩ := step r r₀ hr
  have map_c_four_cube_ne_c_six_sq : c ≠ 0 := by
    rintro rfl
    obtain ⟨κ', h_arg_4878, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (eve_101 X.Ω a))
    have h₁ := congrFun hc j
    have h₂ := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at h₁ h₂
    have h₃ : ψ j a = 0 := by simpa using h₁
    rw [h₂] at h₃
    exact mul_ne_zero h_arg_4878 hj h₃
  have h_mem_864 : u - u₀ ∈ X.period_subgroup_locus := projective_period_change_of_basis E hΛ hκ hD hC map_c_four_cube_ne_c_six_sq (hc.symm.trans hc₀)
  obtain ⟨l, hl, el⟩ := ComplexTorusAction.mem_period_lattice_iff.1 h_mem_864
  obtain ⟨e, e₀, he⟩ := ideal_class_condition.lattice_translation_eigenvalue (X := X) (r ^ 2) hl u₀
  refine ⟨κ * e, mul_ne_zero infinite_place_bounds_1 e₀, fun F F' hF hF' cF => ?_⟩
  rw [h_loc_12557 F F' hF hF' cF, show u = u₀ + chain_of_injective_reindexing l by rw [el]; abel, he F' hF', mul_assoc]

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
