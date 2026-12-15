module

public import P.BinaryLatticeIntegralEstimate_M03856
public import P.ExistsUniformEventualBound_M92021
import P.WeightedScaleMul_M15542

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixSums

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, Moc_101 (𝒜 σ)} {t : R → ∀ σ, Moc_101 (𝒜 σ)} {r r' : FinitelyGeneratedRelAlgClosedBase C R}

theorem matrix_gauge_eq [𝒰.NeBot] (h : flat_valuation_transfer F 𝒰 s u t r) (h' : flat_valuation_transfer F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem flat_valuation_rectangle [𝒰.NeBot] (h : flat_valuation_transfer F 𝒰 s u t r) (h' : flat_valuation_transfer F 𝒰 s u t r') (h'' : flat_valuation_transfer F 𝒰 s' u t r') :
    flat_valuation_transfer F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [matrix_gauge_eq h h']
  exact h'' b a m
end unique

attribute [local irreducible] flat_valuation_transfer

structure FlatUltrafilterModel (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, Moc_101 (𝒜 σ)) (c₀ : C) (r : FinitelyGeneratedRelAlgClosedBase C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  inv_product_pos_and_le_inv_mul_pow : transfer_filter_condition (𝒱 : Filter S) u
  encard_bounded_polynomial_pairs_le : local_transfer_compatibility F (𝒱 : Filter S) u fun (_ : Unit) σ => Moc_101.finite_family_of_curried_bounds (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).Int_103
  matrix_filter_condition : flat_valuation_transfer F (A := fun z : ℕ × S => 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)) 1 (ideal_height_bound_of_extension u)
    (fun _ z => Moc_101.finite_family_of_curried_bounds (𝒜 z.2)) r

section level_seven_fiber_relations
variable {A B : Type} [Fintype A] [Fintype B]

theorem finite_family_cover_eq_zero : (Moc_101.finite_family_of_curried_bounds A).inv_product_pos_and_le_inv_mul_pow = 0 := by simp [Moc_101.inv_product_pos_and_le_inv_mul_pow, Moc_101.finite_family_of_curried_bounds]

theorem integral_polynomial_data_scale {e : Moc_101 A} (h : e.Int_103) {t : ℝ} (ht : 0 ≤ t) : (e.eval_weighted_homogeneous_scale t).Int_103 :=
  ⟨(h.1.eval_weighted_homogeneous_scale ht).trans (Moc_101.integral_polynomial_data_scale t).1, (Moc_101.integral_polynomial_data_scale t).2.trans (h.2.eval_weighted_homogeneous_scale ht)⟩

theorem integral_polynomial_data_mul {e : Moc_101 A} {e' : Moc_101 B} (h : e.Int_103) (h' : e'.Int_103) : (e.mul e').Int_103 :=
  ⟨(h.1.mul h'.1).trans Moc_101.integral_polynomial_data_mul.1, Moc_101.integral_polynomial_data_mul.2.trans (h.2.mul h'.2)⟩

theorem trace_bound_at_one (F : Flat) [Nonempty A] {e : Moc_101 A} (h : e.Int_103) :
    (exi_114 1 (Moc_101.finite_family_of_curried_bounds A) e).ex F 1 = 1 :=
  (le_antisymm ((interpolate_congr (.exists_root_reflection_matrix _) h.1).ex_le_exp_mul F one_pos) ((interpolate_congr (.exists_root_reflection_matrix _) h.2).ex_le_exp_mul F one_pos)).trans
    (uniform_trace_estimate_1 F zero_le_one 1)
end level_seven_fiber_relations

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, Moc_101 (𝒜 σ)} {c₀ : C} {r : FinitelyGeneratedRelAlgClosedBase C Unit}

theorem binary_lattice_estimate (hF : F.finsupp_integer_weight_compatibility) (hu : transfer_filter_condition (𝒱 : Filter S) u)
    (hb : local_transfer_compatibility F (𝒱 : Filter S) u fun (_ : Unit) σ => Moc_101.finite_family_of_curried_bounds (𝒜 σ)) : ∃ r : FinitelyGeneratedRelAlgClosedBase C Unit, r.MatrixNormScaling ∧
      ∀ s > (0 : ℝ), flat_valuation_transfer F (A := fun z : ℕ × S => 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)) s (ideal_height_bound_of_extension u)
        (fun _ z => Moc_101.finite_family_of_curried_bounds (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := exists_norm_scaling_transfer hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => finite_family_cover_eq_zero.le⟩) hb
  exact ⟨r, hr, fun s hs => flat_valuation_transfer.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.exists_root_reflection_matrix _, .exists_root_reflection_matrix _⟩)
    fun _ => Eventually.of_forall fun _ => Moc_101.integral_polynomial_data_scale _⟩

namespace FlatUltrafilterModel
variable (hF : F.finsupp_integer_weight_compatibility) (W : FlatUltrafilterModel F 𝒱 u c₀ r)
include W

include hF in
theorem flat_valuation_of_pos {s : ℝ} (hs : 0 < s) : flat_valuation_transfer F (A := fun z : ℕ × S => 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)) s
    (ideal_height_bound_of_extension u) (fun _ z => Moc_101.finite_family_of_curried_bounds (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := binary_lattice_estimate hF W.inv_product_pos_and_le_inv_mul_pow W.encard_bounded_polynomial_pairs_le
  exact flat_valuation_rectangle W.matrix_filter_condition (h 1 one_pos) (h s hs)

include hF in
theorem norm_const_shift {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', matrix_norm_scaling_smul, h⟩ := binary_lattice_estimate hF W.inv_product_pos_and_le_inv_mul_pow W.encard_bounded_polynomial_pairs_le
  rw [matrix_gauge_eq W.matrix_filter_condition (h 1 one_pos), matrix_gauge_eq W.matrix_filter_condition (h 1 one_pos), ← matrix_norm_scaling_smul.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem eventually_nonempty_family : ∀ᶠ z in (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  eventually_product_iff.2 (Eventually.of_forall fun _ => W.nonempty)

theorem eventually_integral_polynomial_data : ∀ᶠ z in (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)), (ideal_height_bound_of_extension u c₀ z).Int_103 :=
  eventually_product_iff.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => integral_polynomial_data_scale h (by positivity))

theorem gauge_eq_exp_sq_dist : r.tendsto_of_flat_valuation_transfer ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.matrix_filter_condition.tendsto_of_flat_valuation_transfer F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.eventually_integral_polynomial_data, W.eventually_nonempty_family] with z hz hA
  exact (trace_bound_at_one F hz).symm

include hF in
theorem tagged_matrix_rank_formula {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := binary_lattice_integral_estimate F W.eventually_nonempty_family W.inv_product_pos_and_le_inv_mul_pow.adapted_family_of_lift W.eventually_integral_polynomial_data h0 h1 (W.flat_valuation_of_pos hF h0)
    W.matrix_filter_condition a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun eva_108 => hi (Matrix.one_apply_ne eva_108)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem exists_lift_product_submodule : ∃ r₂ : FinitelyGeneratedRelAlgClosedBase (C × C) Unit,
    FlatUltrafilterModel F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have inv_product_pos_and_le_inv_mul_pow : transfer_filter_condition (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.inv_product_pos_and_le_inv_mul_pow c.1
    obtain ⟨B', hB'⟩ := W.inv_product_pos_and_le_inv_mul_pow c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (Moc_101.combined_cover_eq_max ..).trans_le (max_le_max h.1 h.2)⟩
  have encard_bounded_polynomial_pairs_le : local_transfer_compatibility F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => Moc_101.finite_family_of_curried_bounds (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.encard_bounded_polynomial_pairs_le c.1 ()
    obtain ⟨B', hB'⟩ := W.encard_bounded_polynomial_pairs_le c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (FiniteVariableFamily.ex_nonneg ..) ((FiniteVariableFamily.ex_nonneg ..).trans h.1))
    rw [← trace_factor_mul, MatrixRepresentation.weighted_scale_mul]
    exact (interpolate_congr ((Moc_101.integral_polynomial_data_scale η).1.trans (integral_polynomial_data_mul (Moc_101.integral_polynomial_data_scale η) (Moc_101.integral_polynomial_data_scale η)).2)
      (.exists_root_reflection_matrix _)).ex_le_exp_mul F one_pos
  obtain ⟨r₂, -, h₂⟩ := binary_lattice_estimate hF inv_product_pos_and_le_inv_mul_pow encard_bounded_polynomial_pairs_le
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, inv_product_pos_and_le_inv_mul_pow, encard_bounded_polynomial_pairs_le, W.plain.mono fun _ h => integral_polynomial_data_mul h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have adapted_family_of_lift : binary_lattice_criterion (A := fun z : ℕ × S => 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => Moc_101.finite_family_of_curried_bounds (𝒜 z.2) := fun _ => by simpa only [finite_family_cover_eq_zero] using tendsto_const_nhds
  have pulled : flat_valuation_transfer F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (ideal_height_bound_of_extension u c.1 z).mul (ideal_height_bound_of_extension u c.2 z))
      (fun (_ : Unit × Unit) z => (Moc_101.finite_family_of_curried_bounds (𝒜 z.2)).mul (Moc_101.finite_family_of_curried_bounds (𝒜 z.2)))
      (r₂.pull (Tag.map_cell_measure id) (Tag.map_cell_measure fun _ => ())) := by
    refine flat_valuation_transfer.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨Moc_101.integral_polynomial_data_mul.2, Moc_101.integral_polynomial_data_mul.1⟩
    rw [ideal_height_bound_of_extension, ideal_height_bound_of_extension, ← MatrixRepresentation.weighted_scale_mul]
    exact ⟨.exists_root_reflection_matrix _, .exists_root_reflection_matrix _⟩
  have product := flat_valuation_transfer.mul F one_pos W.matrix_filter_condition W.matrix_filter_condition pulled
    W.inv_product_pos_and_le_inv_mul_pow.adapted_family_of_lift adapted_family_of_lift W.inv_product_pos_and_le_inv_mul_pow.adapted_family_of_lift adapted_family_of_lift (W.eventually_nonempty_family.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end FlatUltrafilterModel

end Ari_102.FiniteConfigurations.FiniteMatrixSums
