module

public import P.PowMulMemOfSpanMulLe_M56310

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.Pri_101
open number_field_zeta_condition

theorem valuation_extensions_nonempty : tendsto_of_flat_valuation_transfer.Nonempty := ⟨0, by simp [tendsto_of_flat_valuation_transfer]⟩

theorem box_parametrization_up {A : Type} [IntCast A] {q : SevenIndexConstraint (WittCoordinateLift A) → Prop}
    (hq : ∀ x : SevenIndexConstraint (WittCoordinateLift ℤ), x.AffineRelationSystem → q (x.map fun z l => (z l : A)))
    {x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))} (hx : x.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem) : (up A x).box_parametrization_principle q := by
  induction x with
  | atom y => exact hq y hx
  | sup _ _ ihx ihy | inf _ _ ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

namespace subgroup_set_condition
variable {k : subgroup_set_condition}

theorem WeightParameterBounds.tau_pos (hk : k.WeightParameterBounds) (l : Fin 7) : 0 < k.τ l := by
  fin_cases l <;> simp [subgroup_set_condition.τ, hk.residue_mass.1, one_half_pos.trans hk.theta_sign_exponent.1]

theorem WeightParameterBounds.second_weight_pos (hk : k.WeightParameterBounds) : 0 < k.g₂ := hk.γ₂.1.trans_lt hk.γ₂.2

theorem weyl_constraint_affine_relations {V : Type} {θ : ℝ} (hθ : 0 ≤ θ) : (SevenIndexConstraint.c weyl_element_anticommutes_cartan θ : SevenIndexConstraint V).AffineRelationSystem := by
  refine ⟨fun l => ?_, ⟨6, by norm_num [weyl_element_anticommutes_cartan]⟩, hθ⟩
  fin_cases l <;> simp [weyl_element_anticommutes_cartan]

theorem WeightParameterBounds.constraint_family_box_parametrization (hk : k.WeightParameterBounds) {V : Type} : (k.h : BoundedLatticePairs (SevenIndexConstraint V)).box_parametrization_principle SevenIndexConstraint.AffineRelationSystem :=
  weyl_constraint_affine_relations hk.θ.le

theorem box_parametrization_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : (o γ).box_parametrization_principle SevenIndexConstraint.AffineRelationSystem :=
  ⟨Finset.singleton_nonempty 6, hγ⟩

theorem WeightParameterBounds.box_parametrization_affine_relations (hk : k.WeightParameterBounds) (v : Fin 3) (e : ℕ) : (k.a v e).box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := by
  have h5 : 0 ≤ 5 * k.θ := by linarith [hk.θ]
  simp only [subgroup_set_condition.a, BoundedLatticePairs.box_principle_fold, List.mem_map]
  exact ⟨⟨valuation_extensions_nonempty, h5⟩, by rintro _ ⟨z, -, rfl⟩; exact ⟨valuation_extensions_nonempty, h5⟩⟩

theorem WeightParameterBounds.coordinate_constraint_box_parametrization (hk : k.WeightParameterBounds) (v : Fin 3) : (k.d v).box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := by
  have h3 : 0 ≤ 3 * k.θ := by linarith [hk.θ]
  simp only [subgroup_set_condition.d, BoundedLatticePairs.box_principle_fold, List.mem_map]
  exact ⟨⟨Finset.univ_nonempty, h3⟩,
    by rintro _ ⟨z, -, rfl⟩; exact ⟨Finset.univ_nonempty, h3⟩⟩

theorem weight_pos_of_mem_types {q : Fin 3 × ℕ} (hq : q ∈ k.types) : 0 < k.g q.2 :=
  (Finset.mem_filter.1 hq).2

theorem mem_types_of_weight_pos {v : Fin 3} {e : ℕ} (he : 1 ≤ e ∧ e ≤ k.r₀ ^ 2) (hg : 0 < k.g e) :
    (v, e) ∈ k.types :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 he⟩, hg⟩

theorem WeightParameterBounds.first_box_parametrization (hk : k.WeightParameterBounds) : k.k₁.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := by
  rw [subgroup_set_condition.k₁, BoundedLatticePairs.box_principle_fold]
  refine ⟨⟨hk.constraint_family_box_parametrization, fun l => ?_, ⟨1, ?_⟩, hk.γ₁⟩, ?_⟩
  · fin_cases l <;> simp [w₁, hk.residue_mass.2, hk.theta_sign_exponent.2]
  · simpa [w₁] using hk.theta_sign_exponent.1.le
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hk.box_parametrization_affine_relations _ _, box_parametrization_of_nonneg (by linarith [weight_pos_of_mem_types hq, hk.θ])⟩

theorem WeightParameterBounds.second_box_parametrization (hk : k.WeightParameterBounds) : k.k₂.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem := by
  rw [subgroup_set_condition.k₂, BoundedLatticePairs.box_principle_fold]
  refine ⟨⟨hk.constraint_family_box_parametrization, fun l => ?_, ⟨1, ?_⟩, hk.γ₂.1⟩, ?_⟩
  · fin_cases l <;> simp [w₂, hk.residue_mass.2, hk.theta_sign_exponent.2]
  · simpa [w₂] using hk.theta_sign_exponent.1.le
  · simp only [List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    exact ⟨⟨hk.first_box_parametrization, hk.coordinate_constraint_box_parametrization v⟩, box_parametrization_of_nonneg (by linarith [hk.second_weight_pos, hk.θ])⟩

theorem WeightParameterBounds.exists_small_affine_system (hk : k.WeightParameterBounds) (R : UltrafilterScale) {x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))}
    (hx : x.box_parametrization_principle SevenIndexConstraint.AffineRelationSystem) : (up prime_measure_index_1 x).box_parametrization_principle fun y => y.AffineRelationSystem ∧ y.SmallRangeSequence R k.τ := by
  refine box_parametrization_up (fun y hy => ?_) hx
  cases y <;> exact ⟨hy, by first | exact small_range_of_coordinate_lift R hk.tau_pos _ | trivial⟩

end subgroup_set_condition

section Points
variable (a b u u' : ℕ → ℕ) {l : Fin 7}

theorem first_tuple_eq_coordinate (h4 : (l : ℕ) < 4) : z₁ a b l = valuation_subring_coordinate_criterion a b u u' l := by
  fin_cases l <;> simp_all [z₁, valuation_subring_coordinate_criterion]

theorem second_tuple_eq_mixed (h4 : (l : ℕ) < 4) : z₂ a b l = mixed_monomial_coordinate a b u l := by
  fin_cases l <;> simp_all [z₂, mixed_monomial_coordinate]

theorem mixed_eq_first_tuple (hl : l ∈ tendsto_of_flat_valuation_transfer) (h4 : (l : ℕ) < 4) : mixed_monomial_coordinate a b u l = z₁ a b l := by
  fin_cases l <;> simp_all [tendsto_of_flat_valuation_transfer, mixed_monomial_coordinate, z₁]

end Points

theorem map_residue_lift (i m : ℕ) (x : BoundedLatticePairs (SevenIndexConstraint (WittCoordinateLift ℤ))) :
    (up prime_measure_index_1 x).map (SevenIndexConstraint.map (exists_residue_specialization i m)) = up (ZMod m) x := by
  induction x with
  | atom y => cases y <;> rfl
  | sup x y hx hy => exact congrArg₂ BoundedLatticePairs.sup hx hy
  | inf x y hx hy => exact congrArg₂ BoundedLatticePairs.inf hx hy

section arithmetic_scheme_data
variable (i m : ℕ) (a b : ℕ → ℕ)

theorem residue_second_tuple : exists_residue_specialization i m (z₂ a b) = ![(a i : ZMod m), b i, a i, b i, 0, 0, 0] := by
  funext l; fin_cases l <;> simp [exists_residue_specialization, z₂]

theorem residue_coordinate_tuple (u u' : ℕ → ℕ) :
    exists_residue_specialization i m (valuation_subring_coordinate_criterion a b u u') = ![(a i : ZMod m), b i, 0, 0, u i, u' i, u i] := by
  funext l; fin_cases l <;> simp [exists_residue_specialization, valuation_subring_coordinate_criterion]

theorem residue_mixed_tuple (u : ℕ → ℕ) :
    exists_residue_specialization i m (mixed_monomial_coordinate a b u) = ![(a i : ZMod m), b i, a i, b i, 0, 0, u i] := by
  funext l; fin_cases l <;> simp [exists_residue_specialization, mixed_monomial_coordinate]

variable {a b} {c : ℕ → ℕ}

theorem signature_residue_coordinate (hc : a i + b i = c i) {v : Fin 3} {e : ℕ} {u u' : ℕ → ℕ}
    (wed_100 : ![a, b, c] v i = u i ^ e * u' i) :
    exists_residue_specialization i m (valuation_subring_coordinate_criterion a b u u') = sig v e ![![(b i : ZMod m), a i, b i] v, u i, u' i] := by
  have hc' : (a i : ZMod m) + b i = c i := by rw [← Nat.cast_add, hc]
  have hv' : ((![a, b, c] v i : ℕ) : ZMod m) = (u i : ZMod m) ^ e * u' i := by
    rw [wed_100]; push_cast; ring
  rw [residue_coordinate_tuple]
  funext l
  fin_cases v <;> fin_cases l <;> simp [sig] at hv' ⊢ <;>
    first | linear_combination hv' | linear_combination hc' + hv'

theorem residue_mixed_pair_lift (hc : a i + b i = c i) (v : Fin 3) :
    exists_residue_specialization i m (mixed_monomial_coordinate a b (![a, b, c] v)) = pair_coordinate_lift v ![(a i : ZMod m), b i] := by
  rw [residue_mixed_tuple]
  funext l
  fin_cases v <;> fin_cases l <;> simp [pair_coordinate_lift, ← hc]

end arithmetic_scheme_data

end Ari_102.Pri_101
