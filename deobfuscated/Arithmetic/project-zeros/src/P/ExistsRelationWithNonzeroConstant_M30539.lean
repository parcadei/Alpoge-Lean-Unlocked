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
    (inv : LocalPrimeMeasures_1.equivariant_family_condition_1 (fun N : {N : WeightedIrreducibilityBounds p m // weighted_bound_condition N} => ζ N.1)
      fun (g : fib_100 p m) N => ⟨aeval_preserves_congruence g N.1, N.2.aeval_preserves_congruence g⟩)
    (matrix_map_mul_1 : ∀ l j, j ≤ m + 1 → ∃ o, Mri_100.compatible_ring_filtrations (ζ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j') ∨ fiber_irreducibility_condition 1 l N →
        Mri_100.weighted_witt_matrix_condition (ζ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l) j)) o (ζ N)) :
    ∃ (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (X : EquivariantPrimeFamily m Ω κ) (φ : Ω.toint_102.Hom M.toint_102) (hφ : Fin_101.is_measure_preserving φ),
      ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = ζ N := by
  obtain ⟨Ω, φ, hφ, a, x, mass, hx, move⟩ := LocalPrimeMeasures_1.exists_equivariant_measure_model
    (fun N => Subtype.ext (one_action_eq N.1)) (fun g g' N => Subtype.ext (paired_matrix_action_mul g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [move_bot] using h.bot
  classical
  let h_loc_4676 : WeightedIrreducibilityBounds p m → Ω.F := fun N => if hN : weighted_bound_condition N then x ⟨N, hN⟩ else 0
  have e₀ : ∀ N (hN : weighted_bound_condition N), h_loc_4676 N = x ⟨N, hN⟩ := fun N hN => dite_eq_left hN
  have e : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (h_loc_4676 N) = ζ N := fun N hN => by rw [e₀ N hN, hx]
  refine ⟨Ω, ⟨⟨a.toAdmissibleSubobjectAction, a.eta_100⟩, h_loc_4676, h.pull φ (hφ Unit) e mass, fun g N hN => ?_, fun g l j hj => ?_⟩,
    φ, hφ, e⟩
  · rw [e₀ N hN, e₀ _ (hN.aeval_preserves_congruence g)]; exact move g _
  obtain ⟨o, adj_100, the_104⟩ := matrix_map_mul_1 l j hj
  have kl : Fin_101.is_measure_preserving (φ.comp (a.hom g⁻¹)) := fun ι _ S => (hφ ι _).trans (a.eta_100 g⁻¹ ι S)
  have back : ∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators _ (kl Unit) (h_loc_4676 N) = ζ (aeval_preserves_congruence g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.aeval_preserves_congruence g⁻¹), e₀ N hN, e₀ _ (hN.aeval_preserves_congruence g⁻¹), ← move g⁻¹ ⟨N, hN⟩]
    rfl
  have h_cont_63 : ∀ i, aeval_preserves_congruence g⁻¹ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) i) = homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq 1 l) i := fun i => by
    rw [congruence_map_fixes_base_change, ← inv_mul_cancel g]; rfl
  have hg : ∀ i, weighted_bound_condition (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) i) := fun _ => weighted_bound_span_finite (Set.toFinite _)
  refine ⟨M, _, kl, o, by rw [back _ (hg j), h_cont_63]; exact adj_100, fun N hN => ?_⟩
  have hN' : weighted_bound_condition N := hN.elim (fun ⟨i, _, hi⟩ => hi ▸ hg i) fiber_irreducibility_condition.weighted_bound_of_irreducibility
  rw [back _ (hg j), back _ hN', h_cont_63]
  refine the_104 _ (hN.imp (fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [e, h_cont_63]⟩) fun h => ?_)
  simpa only [inv_mul_cancel] using h.aeval_preserves_congruence g⁻¹

variable [NeZero p] {W : prime_measure_space_2 p} (c : Core W) {n : ℕ}

def lift_independent_sum (ζ : number_field_zeta_condition.IndependentSum c.W' n) : number_field_zeta_condition.IndependentSum W n := fun E a => c.exi_102 (ζ E a)

omit [NeZero p] in
private theorem map_scaled_pair_sum (l : ℝ≥0) {Γ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) :
    c.exi_102 (number_field_zeta_condition.scaled_pair_sum c.W' l Z) = number_field_zeta_condition.scaled_pair_sum W l Z := by
  rw [number_field_zeta_condition.scaled_pair_sum, c.map_nnreal_smul]
  exact congrArg (l • ·) (c.map_valuation_matrix_of_loc h)

omit [NeZero p] in
private theorem map_preserves_zero_constant {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {φ : Ω.toint_102.Hom c.W'.M.toint_102}
    (h : Fin_101.is_measure_preserving φ) (x : Ω.F) :
    Fin_101.map_mem_cone_of_maps_generators (c.φ.comp φ) (h.comp c.eta_100 Unit) x = c.exi_102 (Fin_101.map_mem_cone_of_maps_generators φ (h Unit) x) := rfl

theorem lift_independent_sum_additivity {ζ : number_field_zeta_condition.IndependentSum c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : number_field_zeta_condition.IndependentSumAdditivity ζ κ κ₁ l) :
    number_field_zeta_condition.IndependentSumAdditivity (lift_independent_sum c ζ) κ κ₁ l where
  add E a b hE := by simp only [lift_independent_sum, h.add E a b hE, c.map_pair_add]
  smul E t a hE := by simp only [lift_independent_sum, h.smul E t a hE, c.map_nnreal_smul]
  gram E a b hE := by simp only [lift_independent_sum, (c.preserves_pairing_and_invariant _ _).1, h.gram E a b hE]
  sub E i a hE ha := by simp only [lift_independent_sum, h.sub E i a hE ha]
  modular_action_equivariance E a g hE := by simp only [lift_independent_sum, ← c.map_smul_residue, h.modular_action_equivariance E a g hE]
  finite_polynomial_system_estimate E a α γ β χ ne hβ hE hl := by simp only [lift_independent_sum, h.finite_polynomial_system_estimate E a α γ β χ ne hβ hE hl]
  independent_residue_law E Z f a hE int_109 ha := by
    simp only [lift_independent_sum, ← map_scaled_pair_sum c l int_109.2.1, ← c.map_pair_add, h.independent_residue_law E Z f a hE int_109 ha]
  mod E E' a hE hle_121 := by simpa only [lift_independent_sum, c.coordinate_map_isometry.dist_eq] using h.mod E E' a hE hle_121
  independent_residue_estimate E Z a hE int_109 := by
    show matrix_family_bilinear_form (c.exi_102 _) _ = _
    rw [← map_scaled_pair_sum c 1 (int_109.1.exi_114 int_109.2.1), (c.preserves_pairing_and_invariant _ _).1]
    exact h.independent_residue_estimate E Z a hE int_109
  target_mem_of_evaluation E a _ := (c.mem_range_iff_integrable _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE int_109 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.bounded_observable_iff_image.1 hy
    obtain ⟨x', hx', rfl⟩ := c.bounded_observable_iff_image.1 hy'
    simpa only [lift_independent_sum, ← c.map_pair_add, c.coordinate_map_isometry.dist_eq] using h.prod E Z a b x x' hE int_109 hx hx'
  mean E a hE := by simp only [lift_independent_sum, (c.transfer_preserves_invariants _).2, h.mean E a hE]
  tail E a A hE := by
    simp only [lift_independent_sum, ← c.relation_prime_weight_bound, c.coordinate_map_isometry.dist_eq, (c.preserves_pairing_and_invariant (ζ E a) (ζ E a)).2]
    exact h.tail E a A hE

private def lift_residue_measure_family {ζ : number_field_zeta_condition.IndependentSum c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ}
    {E : σ × Bool → characteristic_locus → ZMod (p ^ n)} (b : ResidueMeasureFamily ζ κ j E) : ResidueMeasureFamily (lift_independent_sum c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  eta_100 β := (b.eta_100 β).comp c.eta_100
  ske_100 β β' N N' ne hN hN' := by
    rw [map_preserves_zero_constant c (b.eta_100 β), map_preserves_zero_constant c (b.eta_100 β'), (c.preserves_pairing_and_invariant _ _).1]
    exact b.ske_100 β β' N N' ne hN hN'
  residue_index_condition β y i hi := congrArg c.exi_102 (b.residue_index_condition β y i hi)
  rational_field_element β i hi := congrArg c.exi_102 (b.rational_field_element β i hi)

theorem BlockNormalForm.exi_102 {ζ : number_field_zeta_condition.IndependentSum c.W' n} {κ : ℝ} (h : BlockNormalForm ζ κ) : BlockNormalForm (lift_independent_sum c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, hz⟩ := h.zeta; ⟨κ₁, l, lift_independent_sum_additivity c hz⟩
  normal E a hE := by
    show RelatedMatrixImages (c.exi_102 (ζ E a))
    rw [RelatedMatrixImages, (c.transfer_preserves_invariants _).1, (c.preserves_pairing_and_invariant (ζ E a) (ζ E a)).2]
    exact h.normal E a hE
  blocks j E hj hE := let ⟨b⟩ := h.blocks j E hj hE; ⟨lift_residue_measure_family c b⟩

end Ari_102.Pri_101
