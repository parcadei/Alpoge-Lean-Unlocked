module

public import P.ExistsRelationWithNonzeroConstant_M12603
public import P.ExistsIterateCloseToConstant_M26719
import P.EventuallyNormSubFderivLeSecondVariabl_M36795

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility
open MetricCone FiniteWeights_9
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

def reduction_relation (x y : ReductionCompatible W n) : Prop :=
  ∀ L L', siegel_uniformization_1 (exi_114 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem uniformization_shear_3 {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) : siegel_uniformization_1 (exi_114 (homogeneous_gluing_base_change E₁ E₂ s) E₂) := by
  obtain ⟨u₁, finite_index_system_data, ind⟩ := uniform_pair_iff.1 hE
  obtain ⟨v, bounded_decomposition_of_component_bounds⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact uniform_pair_iff.2 ⟨v, finite_index_system_data, bounded_decomposition_of_component_bounds⟩

variable {x y z : ReductionCompatible W n}
theorem reduction_relation.smul (h : reduction_relation x y) (c : ℝ≥0) : reduction_relation (ReductionCompatible.mul c x) (ReductionCompatible.mul c y) := fun L L' hL => by
  rw [← smul_metric_cone_box, ← smul_metric_cone_box, h L L' hL]

theorem reduction_relation.gluing_sum_independent (h : reduction_relation x y) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ y E₂ = x (homogeneous_gluing_base_change E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (homogeneous_gluing_base_change E₁ E₂ (t + p)) ⊞₂ y E₂ = x (homogeneous_gluing_base_change E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (uniformization_shear_3 hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [homogeneous_gluing_base_change]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev prime_ideal_extension_step (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem reduction_relation.scaled_pair_sum_step (h : reduction_relation x y) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : ℤ) :
    scaled_pair_sum x y E₁ E₂ (prime_ideal_extension_step p s) = x (homogeneous_gluing_base_change E₁ E₂ s) ⊞₂ y E₂ := by
  have line : projective_linear_combination E₁ E₂ (prime_ideal_extension_step p s) = homogeneous_gluing_base_change E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [homogeneous_gluing_base_change, projective_linear_combination, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.gluing_sum_independent hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem reduction_relation.trans [W.IsDense] (h : reduction_relation x y) (hx : Eqv x) (hy : EquivariantFiltrationAssignment y) (hz : Eqv z) (h' : Le y z) :
    reduction_relation x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := uniform_pair_iff.1 hL
  have finite_of_separating_valuations := fun A : characteristic_locus → ZMod (p ^ n) => (hz.exists_base_coordinates_of_galois_stable_line u').mono (coordinate_pair_relation A L')
  have h_loc_19860 : ∀ {A D}, IndependentTriple A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.preserved_under_nonneg_shift D t.siegel_uniformization_data
    have exists_map_of_commuting_action := hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data
    rw [(indep_dist_and_assoc t.indep_pair n exists_map_of_commuting_action ((hx.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization).mono (observable_relation_prime_power_zero_one A L')) (finite_of_separating_valuations A)).2,
      (indep_dist_and_assoc t'.indep_pair n exists_map_of_commuting_action ((hx.exists_base_coordinates_of_galois_stable_line t'.siegel_uniformization).mono (observable_relation_prime_power_zero_one _ L')) (finite_of_separating_valuations _)).2, binary_sum_comm (y D),
      binary_sum_comm (y D), h A D t.eventually_norm_sub_fderiv_le_second_variable]
  have move₂ : ∀ {A D}, IndependentTriple A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization).mono (observable_relation_prime_power_zero_one A L')
    rw [binary_sum_comm (x A), (indep_dist_and_assoc t.indep_pair (hy.preserved_under_nonneg_shift D t.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data) (finite_of_separating_valuations A) fx).2,
      (indep_dist_and_assoc t'.indep_pair (hy.preserved_under_nonneg_shift _ t'.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line t'.siegel_uniformization_data) (finite_of_separating_valuations A) fx).2,
      h' D L' (uniform_pair_iff.2 ⟨t.siegel_uniformization_data, u', t.coordinate_derivation_criterion⟩)]
  obtain ⟨D, t⟩ := homogeneous_tangent_relation u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← h_loc_19860 t₁, ← move₂ (t₁.left fun c => p * c.1), sum, h_loc_19860 (t.right fun c => c), move₂ t]
  have f₁ : bou_100 (exi_114 L L') (x fun ω => L ω + p * L' ω) :=
    (hx.exists_base_coordinates_of_galois_stable_line t₁.siegel_uniformization).mono (observable_relation_comp_1 (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (exi_114 L L'))
  rw [← dist_eq_zero, ← (indep_dist_and_assoc t.indep_pair (hy.preserved_under_nonneg_shift D t.siegel_uniformization_data) (hy.eqv.exists_base_coordinates_of_galois_stable_line t.siegel_uniformization_data)
    ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ f₁ _ (finite_of_separating_valuations L)) ((box_cone_and_is_closed_of_bounded_parameters _).1.box _ ((hx.exists_base_coordinates_of_galois_stable_line u).mono (observable_relation_prime_power_zero_one L L')) _ (finite_of_separating_valuations L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def filtration_data_of_injective_cast (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => prime_ideal_extension_step p (c i)

theorem fin_three_cast_injective_1 (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => prime_ideal_extension_step p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem card_one_point_triple (hc : Function.Injective fun i => (c i : ZMod p)) : (filtration_data_of_injective_cast p c).card = k := by
  classical
  rw [filtration_data_of_injective_cast, Finset.card_image_of_injective _ (fin_three_cast_injective_1 hc), Finset.card_univ, Fintype.card_fin]

theorem exists_fixed_frame_representative_2 (s : ℤ) : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p (prime_ideal_extension_step p s) = ((s : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (padic_matrix_set_transform p)) s)

theorem periodic_family_of_injective_residues {M : Fin_101.{0} (padic_matrix_set_transform p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (prime_ideal_extension_step p (c i)) = z i) (s : ℤ) : int_109 p c z s = real_place_factor p (filtration_data_of_injective_cast p c) w (prime_ideal_extension_step p s) := by
  classical
  have image : (filtration_data_of_injective_cast p c).map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) =
      Finset.univ.image fun i => ((c i : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) := by
    ext v
    simp [filtration_data_of_injective_cast, exists_fixed_frame_representative_2]
  rw [int_109, real_place_factor, exists_fixed_frame_representative_2]
  refine (finite_point_modification_congr p _ _ _ _ fun v wed_100 => ?_).trans (congrArg (finite_point_modification p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = v := by simpa using wed_100
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← exists_fixed_frame_representative_2, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective]

theorem small_residue_injective (hp : 7 ≤ p) : Function.Injective fun v => (((polynomial_bound_by_sixth_power v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, polynomial_bound_by_sixth_power v < p := fun v => by fin_cases v <;> simp [polynomial_bound_by_sixth_power] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [polynomial_bound_by_sixth_power]

theorem marked_residues_eq_projective_residues : filtration_data_of_injective_cast p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) = projective_residues p := by
  ext v
  simp [filtration_data_of_injective_cast, projective_residues, polynomial_bound_by_sixth_power, Fin.exists_fin_succ, prime_ideal_extension_step]

end Ari_102.PrimeLocalAnalysis.ScaledFiltrationCompatibility
