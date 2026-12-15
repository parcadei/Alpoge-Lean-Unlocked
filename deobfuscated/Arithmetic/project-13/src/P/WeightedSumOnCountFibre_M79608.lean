import P.PrimePowerEvaluation_M69035
import P.PrimeIndexCountEqCard_M04007

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (prime_measure_space_2)

private theorem eval_congr_on_support {α L : Type} [Lattice L] {f g : α → L} {x : BoundedLatticePairs α} (h : x.box_parametrization_principle fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section RationalUltrascale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def residue_support_condition {V : Type} [Zero V] (x : G.WeightedResidueData dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem generator_lattice_pairs_apply {V : Type} [Zero V] (s : RationalUltrascale) (β : G.FilteredNilpotentGenerators dep) : (G.RationalUltrascale.generator_lattice_pairs dep s (V := V) β).box_parametrization_principle residue_support_condition :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem positive_depth_lattice_bound {V : Type} [Zero V] (s : RationalUltrascale) : (G.RationalUltrascale.M dep s (V := V)).box_parametrization_principle residue_support_condition := by
  unfold G.RationalUltrascale.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (BoundedLatticePairs.box_parametrization_cons_iff _ _ _).2 ⟨generator_lattice_pairs_apply s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact generator_lattice_pairs_apply s β

private theorem polynomial_atlas_of_bounded_adjoint {V : Type} [Zero V] (s : RationalUltrascale) : (G.RationalUltrascale.Pol_101 dep s (V := V)).box_parametrization_principle residue_support_condition := by
  refine ⟨positive_depth_lattice_bound s, (BoundedLatticePairs.box_principle_fold _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem ultrascale_matrix_change_space {V V' : Type} [Zero V] [Zero V'] (s : RationalUltrascale) :
    (G.RationalUltrascale.M dep s (V := V)).map (G.WeightedResidueData.map fun _ => (0 : V')) = G.RationalUltrascale.M dep s (V := V') := by
  unfold G.RationalUltrascale.M
  rcases h : (Finset.univ : Finset (G.FilteredNilpotentGenerators dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [BoundedLatticePairs.map, BoundedLatticePairs.bind_combine_lattice_pairs, List.map_map]
    rfl

private theorem ultrascale_zero {V V' : Type} [Zero V] [Zero V'] (s : RationalUltrascale) :
    (G.RationalUltrascale.Pol_101 dep s (V := V)).map (G.WeightedResidueData.map fun _ => (0 : V')) = G.RationalUltrascale.Pol_101 dep s (V := V') := by
  unfold G.RationalUltrascale.Pol_101
  show BoundedLatticePairs.is_homogeneous_bind_bihomogeneous _ (BoundedLatticePairs.inf _ _) = BoundedLatticePairs.inf _ _
  rw [BoundedLatticePairs.is_homogeneous_bind_bihomogeneous]
  congr 1
  · exact ultrascale_matrix_change_space s
  · rw [BoundedLatticePairs.bind_bihomogeneous_fold, List.map_map]
    rfl

private theorem ultrascale_matrix_congr {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : RationalUltrascale) (f : G.WeightedResidueData dep V → L)
    (g : G.WeightedResidueData dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.RationalUltrascale.M dep s (V := V)).eval f = (G.RationalUltrascale.M dep s (V := V')).eval g := by
  rw [← ultrascale_matrix_change_space (V := V) (V' := V') s, BoundedLatticePairs.ring_expr_eval_map]
  refine eval_congr_on_support (BoundedLatticePairs.box_parametrization_principle.mono (fun x hx => ?_) (positive_depth_lattice_bound s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem ultrascale_atlas_congr {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : RationalUltrascale) (f : G.WeightedResidueData dep V → L)
    (g : G.WeightedResidueData dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.RationalUltrascale.Pol_101 dep s (V := V)).eval f = (G.RationalUltrascale.Pol_101 dep s (V := V')).eval g := by
  rw [← ultrascale_zero (V := V) (V' := V') s, BoundedLatticePairs.ring_expr_eval_map]
  refine eval_congr_on_support (BoundedLatticePairs.box_parametrization_principle.mono (fun x hx => ?_) (polynomial_atlas_of_bounded_adjoint s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end RationalUltrascale

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem translate_zero_1 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.NormalizedWeightCoordinates dep → M) :
    G.exists_fraction_of_adjoin_eq dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.exists_fraction_of_adjoin_eq]

omit [Fintype ι] in
private theorem coordinate_matrix_eq_one : Matrix.of (exists_unit_coords_same_valuation dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [exists_unit_coords_same_valuation]
  · simp [exists_unit_coords_same_valuation, h, Ne.symm h]

private theorem linear_independent_update_add_smul {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (wed_100 : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at wed_100 ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := wed_100 _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := wed_100 _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem lifted_basis_update_row {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (witt_vector_ring p)}
    (h : IntegralDifferentialBasis M) {α γ : σ} (eva_108 : α ≠ γ) (χ : witt_vector_ring p) : IntegralDifferentialBasis (M.updateRow α (M α + χ • M γ)) := by
  unfold IntegralDifferentialBasis at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linear_independent_update_add_smul h eva_108 _

private theorem unit_coordinate_matrix_basis : IntegralDifferentialBasis (Matrix.of (exists_unit_coords_same_valuation dep p)) := by
  unfold IntegralDifferentialBasis
  have e : (fun α l => (Matrix.of (exists_unit_coords_same_valuation dep p) α l).coeff 0) = fun α => Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) (G.NormalizedWeightCoordinates dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [exists_unit_coords_same_valuation]
    · simp [exists_unit_coords_same_valuation, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def weighted_sum_on_count_fibre (z : ι → witt_vector_ring p) (S : Finset (G.FilteredNilpotentGenerators dep)) : G.NormalizedWeightCoordinates dep → G.NormalizedWeightCoordinates dep → witt_vector_ring p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then exists_unit_coords_same_valuation dep p α + z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain α.1) • exists_unit_coords_same_valuation dep p (α.1, true)
  else exists_unit_coords_same_valuation dep p α

omit [Fintype ι] in
private theorem count_fibre_empty (z : ι → witt_vector_ring p) : weighted_sum_on_count_fibre z (∅ : Finset (G.FilteredNilpotentGenerators dep)) = exists_unit_coords_same_valuation dep p := by
  funext α
  simp [weighted_sum_on_count_fibre]

private theorem filtered_generator_evaluation (z : ι → witt_vector_ring p) : weighted_sum_on_count_fibre z (Finset.univ : Finset (G.FilteredNilpotentGenerators dep)) = G.exists_fraction_of_adjoin_eq dep z (exists_unit_coords_same_valuation dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [weighted_sum_on_count_fibre, G.exists_fraction_of_adjoin_eq]

omit [Fintype ι] in
private theorem weighted_fiber_matrix_formula (z : ι → witt_vector_ring p) {S : Finset (G.FilteredNilpotentGenerators dep)} {β : G.FilteredNilpotentGenerators dep} (hβ : β ∉ S) :
    Matrix.of (weighted_sum_on_count_fibre z (insert β S)) = (Matrix.of (weighted_sum_on_count_fibre z S)).updateRow (β, false)
      (Matrix.of (weighted_sum_on_count_fibre z S) (β, false) + ((p : witt_vector_ring p) ^ 0 * z (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) • Matrix.of (weighted_sum_on_count_fibre z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [weighted_sum_on_count_fibre, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [weighted_sum_on_count_fibre, this]
    · simp [weighted_sum_on_count_fibre]

variable [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}

private theorem weighted_fibre_matrix_basis (hξ : SumPullbackCompatibility ζ ξ κ) {E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (z : ι → witt_vector_ring p) {s t : G.FilteredNilpotentGenerators dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.FilteredNilpotentGenerators dep)) :
    IntegralDifferentialBasis (Matrix.of (weighted_sum_on_count_fibre z S)) ∧
      ξ E (Matrix.of (weighted_sum_on_count_fibre z S)) (G.wt dep s t) = ξ E (Matrix.of (exists_unit_coords_same_valuation dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [count_fibre_empty]; exact ⟨unit_coordinate_matrix_basis, rfl⟩
  | insert β S hβ ih =>
    rw [weighted_fiber_matrix_formula z hβ]
    have ne : ((β, false) : G.NormalizedWeightCoordinates dep) ≠ (β, true) := by simp
    refine ⟨lifted_basis_update_row ih.1 ne _, ?_⟩
    rw [hξ.finite_polynomial_system_estimate E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.FilteredNilpotentGenerators.mul_mem_of_compatible_extension β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p}
  {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ} {E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n)}

private theorem independent_residue_weight_eq (hξ : SumPullbackCompatibility ζ ξ κ) (hE : siegel_uniformization_1 fun ω α => E α ω) (σ : ℝ) (a b : G.FilteredNilpotentGenerators dep → ℝ≥0)
    (e : ℝ) : weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ ⟨0, a, b, e⟩ = G.independent_residue_weight ζ E σ ⟨0, a, b, e⟩ := by
  unfold weighted_residue_subobject G.independent_residue_weight
  rw [translate_zero_1, translate_zero_1, coordinate_matrix_eq_one]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem residue_matrix_zero_index (hξ : SumPullbackCompatibility ζ ξ κ) (hE : siegel_uniformization_1 fun ω α => E α ω) (σ : ℝ) (z : ι → witt_vector_ring p)
    {a b : G.FilteredNilpotentGenerators dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    weighted_residue_subobject ξ E (G.exists_fraction_of_adjoin_eq dep z (exists_unit_coords_same_valuation dep p)) σ ⟨0, a, b, e⟩ = weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ ⟨0, a, b, e⟩ := by
  unfold weighted_residue_subobject
  rw [translate_zero_1, translate_zero_1, ← filtered_generator_evaluation]
  beta_reduce
  rw [(weighted_fibre_matrix_basis hξ hE z hab _).2]
end Values

theorem prime_measure_bound_holds_1 : prime_measure_bound_4 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.exists_nonsingular_derivative_matrix
  have hE := d.eventually_norm_sub_fderiv_le_second_variable
  have hB : Nonempty (G.FilteredNilpotentGenerators dep) := ⟨hT.choose⟩
  have h_loc_24227 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.discriminant_eq]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.exi_138] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have h_loc_15843 := ok.cartan_matrix_a_pos_def
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have constant_coeff_pos_of_quadratic : 0 < c := Real.sqrt_pos.2 hq
  have h_loc_15842 : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : RationalUltrascale := ⟨c, P.ε, constant_coeff_pos_of_quadratic, hε⟩
  set σ := P.A / c with hσ
  have h_ne_zero_182 : σ ≠ 0 := (div_pos h_loc_15843 constant_coeff_pos_of_quadratic).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have h_mem_1729 : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, h_loc_15842]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.discriminant_eq
  let x : BoundedLatticePairs (G.WeightedResidueData dep (ι → witt_vector_ring p)) :=
    G.RationalUltrascale.M dep s ⊓ .atom ⟨0, exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T), 0, a / σ⟩ ⊔ G.RationalUltrascale.Pol_101 dep s
  have SiegelDomainConditions : (G.RationalUltrascale.M dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) = d.exists_iterate_stable_prime_subset.M P :=
    (ultrascale_matrix_congr s (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) (G.independent_residue_weight ζ E σ) (independent_residue_weight_eq hξ hE σ)).trans (G.PrimeResidueFields.eval_prime_model d hB hA)
  have h_mem_485 : (G.RationalUltrascale.Pol_101 dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) = d.exists_iterate_stable_prime_subset.Pol_101 P :=
    (ultrascale_atlas_congr s (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) (G.independent_residue_weight ζ E σ) (independent_residue_weight_eq hξ hE σ)).trans (G.PrimeResidueFields.eval_polynomial_atlas d hB hA h_mem_1729 hΔ)
  have satisfies_polynomial_system : (G.RationalUltrascale.M dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (G.exists_fraction_of_adjoin_eq dep z (exists_unit_coords_same_valuation dep p)) σ) = d.exists_iterate_stable_prime_subset.M P := by
    rw [← SiegelDomainConditions]
    exact eval_congr_on_support (BoundedLatticePairs.box_parametrization_principle.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact residue_matrix_zero_index hξ hE σ z hab e)
      (positive_depth_lattice_bound s))
  have h_loc_13499 : (G.RationalUltrascale.Pol_101 dep s (V := ι → witt_vector_ring p)).eval (weighted_residue_subobject ξ E (G.exists_fraction_of_adjoin_eq dep z (exists_unit_coords_same_valuation dep p)) σ) = d.exists_iterate_stable_prime_subset.Pol_101 P := by
    rw [← h_mem_485]
    exact eval_congr_on_support (BoundedLatticePairs.box_parametrization_principle.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact residue_matrix_zero_index hξ hE σ z hab e)
      (polynomial_atlas_of_bounded_adjoint s))
  have h_loc_13284 : (weighted_residue_subobject ξ E (G.exists_fraction_of_adjoin_eq dep z (exists_unit_coords_same_valuation dep p)) σ) ⟨0, exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T), 0, a / σ⟩ = characteristic_weight_submodule ξ E z T a := by
    simp only [weighted_residue_subobject, characteristic_weight_submodule, translate_zero_1, div_mul_cancel₀ a h_ne_zero_182, mul_one]
  have h_loc_23832 : (weighted_residue_subobject ξ E (exists_unit_coords_same_valuation dep p) σ) ⟨0, exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T), 0, a / σ⟩ = d.exists_iterate_stable_prime_subset.Y 0 (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0 a := by
    rw [independent_residue_weight_eq hξ hE σ, G.PrimeResidueFields.configuration_reindex_1 d, div_mul_cancel₀ a h_ne_zero_182]
    congr 1
    funext β
    simp
  have frame : IntegralDifferentialBasis (Matrix.of (G.exists_fraction_of_adjoin_eq dep z (exists_unit_coords_same_valuation dep p))) := by
    rw [← filtered_generator_evaluation]
    exact (weighted_fibre_matrix_basis hξ hE z (le_refl (0 : G.FilteredNilpotentGenerators dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (exists_unit_coords_same_valuation dep p) E (G.exists_fraction_of_adjoin_eq dep z (exists_unit_coords_same_valuation dep p)) x hC hE unit_coordinate_matrix_basis hE frame
  simp only [x, BoundedLatticePairs.eval_sup, BoundedLatticePairs.eval_inf, BoundedLatticePairs.eval_atom_1, SiegelDomainConditions, h_mem_485, satisfies_polynomial_system, h_loc_13499, h_loc_13284, h_loc_23832] at this
  rw [← Fin_101.val_eq_ratio_multiplier, ← Fin_101.val_eq_ratio_multiplier]
  exact this.symm

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
