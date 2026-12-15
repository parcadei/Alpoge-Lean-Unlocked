module
public import P.AdjointRelationOfTraceSqEq_M12741
public import P.CoordinateFunctionalCondition_M47848
public import P.ExistsRelationWithNonzeroConstant_M07851
import P.MapMemConeOfMapsGenerators_M61607
import all P.ExistsRelationWithNonzeroConstant_M07851

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime]

theorem indexed_lift_measure_bound {M : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {ζ : WeightedIrreducibilityBounds p m → M.F} (h : FlatNormalSpectralCones m κ ζ)
    (inv : LocalPrimeMeasures_1.equivariant_family_condition_1 (fun N : {N : WeightedIrreducibilityBounds p m // weighted_bound_condition N} => ζ N.1) fun (g : fib_100 p m) N => ⟨aeval_preserves_congruence g N.1, N.2.aeval_preserves_congruence g⟩)
    (matrix_map_mul_1 : ∀ l j, j ≤ m + 1 → ∃ o, Mri_100.compatible_ring_filtrations (ζ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j') ∨ fiber_irreducibility_condition 1 l N →
        Mri_100.weighted_witt_matrix_condition (ζ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j)) o (ζ N)) :
    ∃ (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (X : EquivariantPrimeFamily m Ω κ) (φ : Ω.toint_102.Hom M.toint_102) (hφ : Fin_101.is_measure_preserving φ),
      ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = ζ N := by
  classical
  obtain ⟨Ω, φ, hφ, a, x₀, mass, hx, move⟩ := LocalPrimeMeasures_1.exists_equivariant_measure_model
    (σ := fun (g : fib_100 p m) (N : {N : WeightedIrreducibilityBounds p m // weighted_bound_condition N}) => ⟨aeval_preserves_congruence g N.1, N.2.aeval_preserves_congruence g⟩)
    (fun N => Subtype.ext (one_action_eq N.1)) (fun g g' N => Subtype.ext (paired_matrix_action_mul g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [move_bot] using h.bot
  let h_loc_4676 : WeightedIrreducibilityBounds p m → Ω.F := fun N => if hN : weighted_bound_condition N then x₀ ⟨N, hN⟩ else 0
  have h_loc_21818 : ∀ {N} (hN : weighted_bound_condition N), h_loc_4676 N = x₀ ⟨N, hN⟩ := fun hN => dite_eq_left hN
  have e : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (h_loc_4676 N) = ζ N := fun N hN => by rw [h_loc_21818 hN, hx]
  have modular_action_equivariance : ∀ g N, weighted_bound_condition N → a.adjoint_sub_eq_smul_imaginary_unit g (h_loc_4676 N) = h_loc_4676 (aeval_preserves_congruence g N) := fun g N hN => by
    rw [h_loc_21818 hN, h_loc_21818 (hN.aeval_preserves_congruence g), move]
  refine ⟨Ω, ⟨⟨a.toAdmissibleSubobjectAction, a.eta_100⟩, h_loc_4676, h.pull φ (hφ Unit) e mass, modular_action_equivariance, fun g l j hj => ?_⟩, φ, hφ, e⟩
  have eta_100 : Fin_101.is_measure_preserving (φ.comp (a.hom g⁻¹)) := Fin_101.is_measure_preserving.comp (a.eta_100 g⁻¹) hφ
  have back : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators (φ.comp (a.hom g⁻¹)) (eta_100 Unit) (h_loc_4676 N) = ζ (aeval_preserves_congruence g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.aeval_preserves_congruence g⁻¹), ← modular_action_equivariance g⁻¹ N hN]
    rfl
  have line : ∀ i, aeval_preserves_congruence g⁻¹ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) i) = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) i := fun i => by
    rw [congruence_map_fixes_base_change, ← inv_mul_cancel g]
    rfl
  obtain ⟨o, adj_100, the_104⟩ := matrix_map_mul_1 l j hj
  refine ⟨M, φ.comp (a.hom g⁻¹), eta_100, o, by rwa [back _ (.inl (homogeneous_base_change_fg _ _)), line], fun N hN => ?_⟩
  rw [back _ (.inl (homogeneous_base_change_fg _ _)), line]
  rcases hN with ⟨i, hi, rfl⟩ | hN
  · rw [back _ (.inl (homogeneous_base_change_fg _ _)), line]
    exact the_104 _ (.inl ⟨i, hi, rfl⟩)
  · rw [back _ hN.weighted_bound_of_irreducibility]
    exact the_104 _ (.inr (by simpa only [inv_mul_cancel] using hN.aeval_preserves_congruence g⁻¹))

variable [NeZero p] {W : prime_measure_space_2 p} (c : Core W) {n : ℕ}

def lift_independent_sum (ζ : number_field_zeta_condition.IndependentSum c.W' n) : number_field_zeta_condition.IndependentSum W n := fun E a => c.exi_102 (ζ E a)

omit [NeZero p] in
private theorem independent_sum_transfer_apply (ζ : number_field_zeta_condition.IndependentSum c.W' n) {σ : Type} [Fintype σ] (E : σ → characteristic_locus → ZMod (p ^ n)) (a) :
    lift_independent_sum c ζ E a = c.exi_102 (ζ E a) := rfl

omit [NeZero p] in
private theorem map_preserves_zero_constant {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom c.W'.M.toint_102} (h : Fin_101.is_measure_preserving φ) (x : Ω.F) :
    Fin_101.map_mem_cone_of_maps_generators (c.φ.comp φ) (h.comp c.eta_100 Unit) x = c.exi_102 (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x) := Mri_100.ext rfl

omit [NeZero p] in
private theorem map_scaled_pair_sum (l : ℝ≥0) {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) : c.exi_102 (number_field_zeta_condition.scaled_pair_sum c.W' l Z) = number_field_zeta_condition.scaled_pair_sum W l Z :=
  (c.map_nnreal_smul l (witt_lift_matrix_condition c.W' Z)).trans (congrArg (l • ·) (c.map_valuation_matrix_of_loc h))

theorem lift_independent_sum_additivity {ζ : number_field_zeta_condition.IndependentSum c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : number_field_zeta_condition.IndependentSumAdditivity ζ κ κ₁ l) :
    number_field_zeta_condition.IndependentSumAdditivity (lift_independent_sum c ζ) κ κ₁ l where
  add E a b hE := by rw [independent_sum_transfer_apply, independent_sum_transfer_apply, independent_sum_transfer_apply, h.add E a b hE, c.map_pair_add]
  smul E t a hE := by rw [independent_sum_transfer_apply, independent_sum_transfer_apply, h.smul E t a hE, c.map_nnreal_smul]
  gram E a b hE := by rw [independent_sum_transfer_apply, independent_sum_transfer_apply, (c.preserves_pairing_and_invariant _ _).1, h.gram E a b hE]
  sub E i a hE h0 := by rw [independent_sum_transfer_apply, independent_sum_transfer_apply, h.sub E i a hE h0]
  modular_action_equivariance E a g hE := by rw [independent_sum_transfer_apply, independent_sum_transfer_apply, ← c.map_smul_residue, h.modular_action_equivariance E a g hE]
  finite_polynomial_system_estimate E a α γ β χ ne hβ hE hl := by rw [independent_sum_transfer_apply, independent_sum_transfer_apply, h.finite_polynomial_system_estimate E a α γ β χ ne hβ hE hl]
  independent_residue_law E Z f a hE int_109 ha := by
    rw [independent_sum_transfer_apply, independent_sum_transfer_apply, ← map_scaled_pair_sum c l int_109.2.1, ← c.map_pair_add, ← c.map_pair_add, h.independent_residue_law E Z f a hE int_109 ha]
  mod E E' a hE hle_121 := by
    rw [independent_sum_transfer_apply, independent_sum_transfer_apply, c.coordinate_map_isometry.dist_eq]
    exact h.mod E E' a hE hle_121
  independent_residue_estimate E Z a hE int_109 := by
    rw [independent_sum_transfer_apply, ← map_scaled_pair_sum c 1 (hE.1.exi_114 int_109.2.1), (c.preserves_pairing_and_invariant _ _).1, h.independent_residue_estimate E Z a hE int_109]
  target_mem_of_evaluation E a _ := (c.mem_range_iff_integrable _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE int_109 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.bounded_observable_iff_image.1 hy
    obtain ⟨x', hx', rfl⟩ := c.bounded_observable_iff_image.1 hy'
    rw [independent_sum_transfer_apply, independent_sum_transfer_apply, ← c.map_pair_add, ← c.map_pair_add, c.coordinate_map_isometry.dist_eq, c.coordinate_map_isometry.dist_eq,
      c.coordinate_map_isometry.dist_eq, h.prod E Z a b x x' hE int_109 hx hx']
  mean E a hE := by rw [independent_sum_transfer_apply, (c.transfer_preserves_invariants _).2, h.mean E a hE]
  tail E a A hE := by
    rw [independent_sum_transfer_apply, ← c.relation_prime_weight_bound, c.coordinate_map_isometry.dist_eq, (c.preserves_pairing_and_invariant _ 0).2]
    exact h.tail E a A hE

private def lift_residue_measure_family {ζ : number_field_zeta_condition.IndependentSum c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → characteristic_locus → ZMod (p ^ n)}
    (b : ResidueMeasureFamily ζ κ j E) : ResidueMeasureFamily (lift_independent_sum c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  eta_100 β := (b.eta_100 β).comp c.eta_100
  ske_100 β β' N N' ne hN hN' := by
    rw [map_preserves_zero_constant c (b.eta_100 β), map_preserves_zero_constant c (b.eta_100 β'), (c.preserves_pairing_and_invariant _ _).1, b.ske_100 β β' N N' ne hN hN']
  residue_index_condition β y i hi := by rw [map_preserves_zero_constant c (b.eta_100 β), b.residue_index_condition β y i hi, independent_sum_transfer_apply]
  rational_field_element β i hi := by rw [map_preserves_zero_constant c (b.eta_100 β), b.rational_field_element β i hi, independent_sum_transfer_apply]

theorem BlockNormalForm.exi_102 {ζ : number_field_zeta_condition.IndependentSum c.W' n} {κ : ℝ} (h : BlockNormalForm ζ κ) : BlockNormalForm (lift_independent_sum c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, z⟩ := h.zeta; ⟨κ₁, l, lift_independent_sum_additivity c z⟩
  normal E a hE := (related_matrix_images_map_iff c.φ (c.eta_100 Unit)).2 (h.normal E a hE)
  blocks j E hj hE := (h.blocks j E hj hE).map (lift_residue_measure_family c)

end Ari_102.Pri_101
