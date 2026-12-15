module
public import P.ExistsRightInverseMinorBound_M48473

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

abbrev chart_residue_index : Type := ZMod ((L.q₀ : ℕ) ^ L.b₀)
abbrev residue_parameter_type : Type := ZMod ((L.q₀ : ℕ) ^ L.b₁)
abbrev finite_family_type : Type := (k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))
abbrev differential_continuity_condition_35 : Type := Fin L.N → L.residue_parameter_type × L.chart_residue_index

def IntegralMatrixLift : characteristic_locus → L.finite_family_type := fun ω k => L.X k ω

def OrthogonalParitySystem : characteristic_locus → L.differential_continuity_condition_35 := fun ω j => (L.admissible_parameter_pair j ω, L.hypersurface_coefficient_family j ω)

theorem uniform_of_surjective_additive {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : characteristic_locus → Γ}
    (h : siegel_uniformization_1 E) (f : Γ →+ Δ) (hf : Function.Surjective f) : siegel_uniformization_1 fun ω => f (E ω) :=
  siegel_uniformization_1.comp h (prime_condition_of_surjective f hf)

def residue_product_hom : L.finite_family_type × L.chart_residue_index × L.residue_parameter_type × L.differential_continuity_condition_35 →+ L.chart_residue_index × L.residue_parameter_type × L.differential_continuity_condition_35 := AddMonoidHom.snd _ _

def toC : L.finite_family_type × L.chart_residue_index × L.residue_parameter_type × L.differential_continuity_condition_35 →+ L.differential_continuity_condition_35 :=
  (AddMonoidHom.snd L.residue_parameter_type L.differential_continuity_condition_35).comp ((AddMonoidHom.snd L.chart_residue_index (L.residue_parameter_type × L.differential_continuity_condition_35)).comp L.residue_product_hom)

def toX : L.finite_family_type × L.chart_residue_index × L.residue_parameter_type × L.differential_continuity_condition_35 →+ L.finite_family_type := AddMonoidHom.fst _ _

theorem uniformization_joint_lift : siegel_uniformization_1 (exi_114 L.IntegralMatrixLift L.OrthogonalParitySystem) :=
  uniform_of_surjective_additive L.eventually_norm_sub_fderiv_le_second_variable (L.toX.prod L.toC) (by rintro ⟨x, c⟩; exact ⟨(x, 0, 0, c), rfl⟩)

theorem uniform_integral_lift_pair : siegel_uniformization_1 (exi_114 L.IntegralMatrixLift L.Z) :=
  uniform_of_surjective_additive L.eventually_norm_sub_fderiv_le_second_variable (L.toX.prod ((AddMonoidHom.fst L.chart_residue_index (L.residue_parameter_type × L.differential_continuity_condition_35)).comp L.residue_product_hom))
    (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩)

theorem uniform_parameter_triple {j : ℕ} (hj : j < L.N) : siegel_uniformization_1 (exi_114 (exi_114 L.IntegralMatrixLift (L.hypersurface_coefficient_family j)) (L.admissible_parameter_pair j)) := by
  let toJ : L.finite_family_type × L.chart_residue_index × L.residue_parameter_type × L.differential_continuity_condition_35 →+ L.residue_parameter_type × L.chart_residue_index :=
    (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.residue_parameter_type × L.chart_residue_index) ⟨j, hj⟩).comp L.toC
  exact uniform_of_surjective_additive L.eventually_norm_sub_fderiv_le_second_variable ((L.toX.prod ((AddMonoidHom.snd L.residue_parameter_type L.chart_residue_index).comp toJ)).prod
    ((AddMonoidHom.fst L.residue_parameter_type L.chart_residue_index).comp toJ))
    (by rintro ⟨⟨x, z⟩, r⟩; exact ⟨(x, 0, 0, Pi.single ⟨j, hj⟩ (r, z)), by simp [toJ, toC, residue_product_hom, toX]⟩)

abbrev map_aeval_eq_zero_of_ker_le : ℕ := (L.q₀ : ℕ) ^ (2 * L.b - 1)
abbrev residue_count : ℕ := (L.q₀ : ℕ) ^ ((2 * L.b - 1) * L.n)
abbrev residue_set_size : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)

def ρ : ℤ := ∑ k ∈ Finset.range L.n, (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ k

theorem pow_le_span_theta_addition : (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ L.n = (L.residue_count : ℤ) := by
  simp only [map_aeval_eq_zero_of_ker_le, residue_count]
  push_cast
  rw [← pow_mul]

theorem residue_size_eq_count_mul : L.residue_set_size = L.residue_count * L.B₀ := by
  simp only [residue_set_size, residue_count, B₀]
  rw [← pow_add]
  congr 1
  have h1 := L.one_le_b
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

theorem cast_residue_size : (L.residue_set_size : ℤ) = (L.residue_count : ℤ) * (L.B₀ : ℤ) := by
  rw [L.residue_size_eq_count_mul]
  push_cast
  ring

theorem residue_count_dvd_pow : L.residue_count ∣ (L.q₀ : ℕ) ^ L.b₁ := by
  apply pow_dvd_pow
  have := L.residue_scale_eq
  calc (2 * L.b - 1) * L.n ≤ 2 * L.b * L.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ L.b₁ := this

def finite_relation_composition (p : ZMod L.residue_count × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : ZMod L.residue_set_size :=
  ((p.1.val + L.residue_count * p.2.val : ℕ) : ZMod L.residue_set_size)

theorem paired_residue_index_lt (p : ZMod L.residue_count × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : p.1.val + L.residue_count * p.2.val < L.residue_set_size := by
  rw [L.residue_size_eq_count_mul]
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + L.residue_count * p.2.val < L.residue_count + L.residue_count * p.2.val := by omega
    _ = L.residue_count * (p.2.val + 1) := by ring
    _ ≤ L.residue_count * L.B₀ := Nat.mul_le_mul_left _ h2

theorem residue_index_injective_1 : Function.Injective L.finite_relation_composition := by
  intro p p' h
  have wed_100 := congrArg ZMod.val h
  simp only [finite_relation_composition] at wed_100
  rw [ZMod.val_natCast_of_lt (L.paired_residue_index_lt p), ZMod.val_natCast_of_lt (L.paired_residue_index_lt p')] at wed_100
  have hpos : 0 < L.residue_count := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : p.1.val = p'.1.val := by
    have := congrArg (· % L.residue_count) wed_100
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
  have h2 : p.2.val = p'.2.val := by
    have := congrArg (· / L.residue_count) wed_100
    simpa [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (ZMod.val_lt _)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

def residue_block_equiv : ZMod L.residue_count × ZMod ((L.q₀ : ℕ) ^ L.b₀) ≃ ZMod L.residue_set_size :=
  Equiv.ofBijective L.finite_relation_composition ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.residue_index_injective_1, by simp [ZMod.card, L.residue_size_eq_count_mul, B₀]⟩)

def residue_add_hom : L.residue_parameter_type →+ ZMod L.residue_count :=
  (AddMonoidHom.mulLeft (L.ρ : ZMod L.residue_count)).comp (ZMod.castHom L.residue_count_dvd_pow (ZMod L.residue_count)).toAddMonoidHom

theorem residue_map_eq_mul (r : L.residue_parameter_type) : L.residue_add_hom r = ((L.ρ * (r.val : ℤ) : ℤ) : ZMod L.residue_count) := by
  show (L.ρ : ZMod L.residue_count) * (ZMod.castHom L.residue_count_dvd_pow (ZMod L.residue_count)) r = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem is_unit_rho : IsUnit (L.ρ : ZMod L.residue_count) := by
  rcases Nat.eq_zero_or_pos L.n with h | h
  · have h1 : L.residue_count = 1 := by simp [residue_count, h]
    haveI : Subsingleton (ZMod     L.residue_count) := by rw [h1]; infer_instance
    exact isUnit_of_subsingleton   _
  · obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
    have hρ : (L.ρ : ZMod L.residue_count) =
        1 + (L.map_aeval_eq_zero_of_ker_le : ZMod L.residue_count) * ∑ k ∈ Finset.range m, (L.map_aeval_eq_zero_of_ker_le : ZMod L.residue_count) ^ k := by
      simp only [ρ]
      rw [show Finset.range L.n = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
      push_cast
      rw [Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hρ]
    apply IsNilpotent.isUnit_one_add
    refine ⟨L.n, ?_⟩
    have hz : (L.map_aeval_eq_zero_of_ker_le : ZMod L.residue_count) ^ L.n = 0 := by
      have h2 : (L.map_aeval_eq_zero_of_ker_le : ℕ) ^ L.n = L.residue_count := by simp only [map_aeval_eq_zero_of_ker_le, residue_count, ← pow_mul]
      rw [← Nat.cast_pow, h2, ZMod.natCast_self]
    rw [mul_pow, hz, zero_mul]

theorem residue_hom_surjective : Function.Surjective L.residue_add_hom := by
  intro y
  obtain ⟨u, hu⟩ := L.is_unit_rho
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom L.residue_count_dvd_pow (ZMod L.residue_count)) (↑u⁻¹ * y)
  refine ⟨r, ?_⟩
  have : L.residue_add_hom r = (L.ρ : ZMod L.residue_count) * ZMod.castHom L.residue_count_dvd_pow (ZMod L.residue_count) r := rfl
  rw [this, hr, ← hu]
  simp

def card_fun_le_shifted_bound (r : L.residue_parameter_type) : L.chart_residue_index := ((L.ρ * (r.val : ℤ) / (L.residue_count : ℤ) : ℤ) : L.chart_residue_index)

def residue_parameter_index_perm : L.residue_parameter_type × L.chart_residue_index ≃ L.residue_parameter_type × L.chart_residue_index where
  toFun p := (p.1, p.2 + L.card_fun_le_shifted_bound p.1)
  invFun p := (p.1, p.2 - L.card_fun_le_shifted_bound p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem residue_block_formula (r : L.residue_parameter_type) (z : L.chart_residue_index) : L.finite_relation_composition (L.residue_add_hom r, z + L.card_fun_le_shifted_bound r) =
    ((L.ρ * (r.val : ℤ) + (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ L.n * (z.val : ℤ) : ℤ) : ZMod L.residue_set_size) := by
  set x := L.ρ * (r.val : ℤ) with hx
  have ha : ((L.residue_add_hom r).val : ℤ) = x % L.residue_count := by rw [residue_map_eq_mul, ZMod.val_intCast]
  have hc : ((L.card_fun_le_shifted_bound r).val : ℤ) = x / L.residue_count % L.B₀ := by
    rw [card_fun_le_shifted_bound, ZMod.val_intCast]
  have hz : (((z + L.card_fun_le_shifted_bound r).val : ℕ) : ℤ) = ((z.val : ℤ) + x / L.residue_count) % L.B₀ := by
    rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add, hc]
    show ((z.val : ℤ) + x / L.residue_count % L.B₀) % (L.B₀ : ℤ) = _
    rw [Int.add_emod_emod]
  have hr : L.finite_relation_composition (L.residue_add_hom r, z + L.card_fun_le_shifted_bound r) =
      ((((L.residue_add_hom r).val : ℤ) + (L.residue_count : ℤ) * (((z + L.card_fun_le_shifted_bound r).val : ℕ) : ℤ) : ℤ) : ZMod L.residue_set_size) := by
    simp [finite_relation_composition]
  rw [hr, ha, hz, L.pow_le_span_theta_addition, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨((z.val : ℤ) + x / L.residue_count) / L.B₀, ?_⟩
  rw [L.cast_residue_size]
  have e1 := Int.emod_add_mul_ediv x (L.residue_count : ℤ)
  have e2 := Int.emod_add_mul_ediv ((z.val : ℤ) + x / L.residue_count) (L.B₀ : ℤ)
  linear_combination (-1 : ℤ) * e1 - (L.residue_count : ℤ) * e2

def reindexed_coordinate_locus : characteristic_locus → (Fin L.N → ZMod L.residue_set_size) :=
  fun ω j => ((L.ρ * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω + (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ L.n * exists_uniform_adjoint_residual_bound (L.hypersurface_coefficient_family j) ω : ℤ) : ZMod L.residue_set_size)

theorem reindexed_observable_relation : observable_relation L.reindexed_coordinate_locus L.OrthogonalParitySystem := by
  intro ω ω' h
  funext j
  have := congrFun h j
  simp only [OrthogonalParitySystem, Prod.mk.injEq] at this
  simp only [reindexed_coordinate_locus, exists_uniform_adjoint_residual_bound, this.1, this.2]

theorem uniform_reindexed_coordinates (hC : siegel_uniformization_1 L.OrthogonalParitySystem) : siegel_uniformization_1 L.reindexed_coordinate_locus := by
  let polynomial_continuation_holds := Equiv.piCongrRight fun _ : Fin L.N => L.residue_parameter_index_perm
  let h2 : L.differential_continuity_condition_35 →+ (Fin L.N → ZMod L.residue_count × L.chart_residue_index) :=
    Pi.addMonoidHom fun j => (L.residue_add_hom.prodMap (AddMonoidHom.id L.chart_residue_index)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.residue_parameter_type × L.chart_residue_index) j)
  have det_eq_weight_two_minor : Function.Surjective h2 := by
    intro d
    refine ⟨fun j => ((L.residue_hom_surjective (d j).1).choose, (d j).2), ?_⟩
    funext j
    show (L.residue_add_hom (L.residue_hom_surjective (d j).1).choose, (d j).2) = d j
    rw [(L.residue_hom_surjective (d j).1).choose_spec]
  let h_loc_19322 := Equiv.piCongrRight fun _ : Fin L.N => L.residue_block_equiv
  have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv hC polynomial_continuation_holds
  have h3 := FiniteMeasureModels.siegel_uniformization_comp_equiv (siegel_uniformization_1.comp h1 (prime_condition_of_surjective h2 det_eq_weight_two_minor)) h_loc_19322
  convert h3 using 1
  funext ω j
  change _ = L.finite_relation_composition (L.residue_add_hom (L.admissible_parameter_pair j ω), L.hypersurface_coefficient_family j ω + L.card_fun_le_shifted_bound (L.admissible_parameter_pair j ω))
  rw [L.residue_block_formula]
  rfl

def integer_index (x : L.finite_family_type) : ℤ := (∑ k : Fin L.n, (L.s : ℤ) ^ (k : ℕ) * ((x k).val : ℤ)) / (L.q₀ : ℤ) ^ L.n

def upper_half_plane_quadruple (j : ℕ) : characteristic_locus → ZMod L.residue_set_size :=
  fun ω => ((L.integer_index (L.IntegralMatrixLift ω) + L.ρ * exists_uniform_adjoint_residual_bound (L.admissible_parameter_pair j) ω + (L.map_aeval_eq_zero_of_ker_le : ℤ) ^ L.n * exists_uniform_adjoint_residual_bound (L.hypersurface_coefficient_family j) ω : ℤ) : ZMod L.residue_set_size)

theorem uniform_upper_half_plane_family : siegel_uniformization_1 (fun ω (j : Fin L.N) => L.upper_half_plane_quadruple j ω) := by
  obtain ⟨-, hC, hi⟩ := uniform_pair_iff.mp L.uniformization_joint_lift
  have hT := L.uniform_reindexed_coordinates hC
  have h_mem_2404 : Indep L.reindexed_coordinate_locus L.IntegralMatrixLift := hi.symm.mono L.reindexed_observable_relation fun _ _ h => h
  have := (Indep.finite_polynomial_system_estimate hT h_mem_2404 fun x => Equiv.addLeft fun _ : Fin L.N => ((L.integer_index x : ℤ) : ZMod L.residue_set_size)).1
  convert this using 1
  funext ω j
  simp only [upper_half_plane_quadruple, reindexed_coordinate_locus, Equiv.coe_addLeft, Pi.add_apply]
  push_cast
  ring

end PrimeBoundParameters
end com_125
