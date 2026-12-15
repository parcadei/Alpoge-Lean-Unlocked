module
public import P.ExistsRightInverseMinorBound_M08549
public import P.UniformizationRowSum_M31066
public import P.ZmodPairMapApply_M29121
public import P.ObservableRelationTrans_M08247

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace FiniteResidueRings

theorem zmod_mixed_radix_add (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (x : ℕ) (y : ZMod m) :
    ((((x : ℤ) + (s : ℤ) * (y.val : ℤ)) : ℤ) : ZMod m') =
      ((((x : ZMod s)).val + s * (y + ((x / s : ℕ) : ZMod m)).val : ℕ) : ZMod m') := by
  have e : y + ((x / s : ℕ) : ZMod m) = ((y.val + x / s : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ZMod.val_natCast, e, ZMod.val_natCast, ← zmod_add_mul_reduce s m m' x y.val hm]
  push_cast
  ring

end FiniteResidueRings

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace IntegralBasisPrimeParameters
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem basis_coordinates_uniformization : ∀ d k, G.n - k = d → k ≤ G.n → siegel_uniformization_1 (fun ω => basis_coordinates_mod b (G.M k) (G.exi_138 k ω)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = G.n := by omega
    subst hk'
    have hM : G.B₀ = G.M G.n := (NumberFieldResidues_1.terminal_modulus_eq_base G).symm
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv (NumberFieldResidues_1.configuration_uniformization G)
      (Equiv.piCongrRight fun _ : D => (ZMod.ringEquivCongr hM).toEquiv)
    convert h using 1
    funext ω
    funext j
    apply ZMod.val_injective
    rw [NumberFieldResidues_1.terminal_residue_eq G ω, NumberFieldResidues_1.residual_bound_coordinate, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [← hM]; exact ZMod.val_lt _)]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply]
    exact (ZMod.ringEquivCongr_val hM (G.Z ω j)).symm
  | succ d ih =>
    intro k hd hk
    have analytic_bound_of_normalizer_reduction : k < G.n := by omega
    have : NeZero G.s := ⟨(NumberFieldResidues_1.scale_pos_1 G).ne'⟩
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk : G.s * G.M (k + 1) = G.M k := (NumberFieldResidues_1.directional_succ_mul G analytic_bound_of_normalizer_reduction).symm
    have h_loc_20222 := Indep.finite_polynomial_system_estimate hY (NumberFieldResidues_1.successor_residue_coordinates G analytic_bound_of_normalizer_reduction).symm
      (fun x : mem_of_coordinate_extension D (G.MonotoneOrbitBounds k) => Equiv.addRight (fun j => (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1)))))
    have hs := NumberFieldResidues_1.step_dvd_orbit_bound G k
    have hA : siegel_uniformization_1 (fun ω => fun j => (((G.X k ω j).val : ℕ) : ZMod G.s)) := by
      have hf : Function.Surjective ((ZMod.castHom hs (ZMod G.s)).toAddMonoidHom.compLeft D) := by
        intro y
        choose f hf using fun j => ZMod.ringHom_surjective (ZMod.castHom hs (ZMod G.s)) (y j)
        exact ⟨f, funext hf⟩
      have h := siegel_uniformization_1.comp (NumberFieldResidues_1.uniformization_of_lt G analytic_bound_of_normalizer_reduction) (prime_condition_of_surjective _ hf)
      convert h using 1
      funext ω
      funext j
      exact (ZMod.cast_eq_val (G.X k ω j)).symm
    have h_le_7119 := h_loc_20222.2.symm.mono
      (FiniteMeasureModels.observable_relation_comp_1 (G.X k) fun x : mem_of_coordinate_extension D (G.MonotoneOrbitBounds k) => fun j => (((x j).val : ℕ) : ZMod G.s))
      (FiniteMeasureModels.random_variable_relation_refl _)
    have hP := uniform_pair_iff.2 ⟨hA, h_loc_20222.1, h_le_7119⟩
    have hR := FiniteMeasureModels.siegel_uniformization_comp_equiv hP (FiniteResidueRings.coordinate_extension_equiv (D := D) G.s (G.M (k + 1)) (G.M k) hMk)
    convert hR using 1
    funext ω
    funext j
    rw [FiniteResidueRings.zmod_pair_map_apply, NumberFieldResidues_1.successive_minor_residue_bound G analytic_bound_of_normalizer_reduction ω, basis_coordinates_mod_lift_1 b,
      show ∀ t, basis_coordinates_mod b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl,
      map_add, Finsupp.add_apply, repr_lift_apply b, NumberFieldResidues_1.repr_nat_cast_mul,
      NumberFieldResidues_1.modular_coordinate_val_eq G (by omega : k + 1 ≤ G.n)]
    exact FiniteResidueRings.zmod_mixed_radix_add G.s (G.M (k + 1)) (G.M k) hMk _ _

theorem uniform_basis_coordinates {k : ℕ} (hk : k ≤ G.n) : siegel_uniformization_1 (fun ω => basis_coordinates_mod b (G.M k) (G.exi_138 k ω)) :=
  G.basis_coordinates_uniformization _ k rfl hk

theorem reconstruct_basis_coordinates_mod {k : ℕ} (hk : k ≤ G.n) : (fun ω => exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M k) (G.exi_138 k ω))) = G.exi_138 k := by
  funext ω
  exact NumberFieldResidues_1.modular_coordinates_recover_minor G hk ω

theorem observable_tail_relation {k : ℕ} (hk : k ≤ G.n) :
    observable_relation (G.exi_138 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) :=
  NumberFieldResidues_1.observable_tail_relation G hk

theorem minor_average_bound {k : ℕ} (hk : k < G.n) :
    thi_100 (fun ω => G.exi_138 k ω ≠ exists_uniform_adjoint_residual_bound b (G.X k ω) + (G.s : 𝓞 L) * G.exi_138 (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have : NeZero G.s := ⟨(NumberFieldResidues_1.scale_pos_1 G).ne'⟩
  have hY := G.uniform_basis_coordinates (k := k + 1) (by omega)
  have hind : Indep (fun ω => basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω))
      (fun ω => (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) :=
    (NumberFieldResidues_1.successor_residue_coordinates G hk).symm.mono (FiniteMeasureModels.random_variable_relation_refl _)
      (FiniteMeasureModels.observable_relation_comp_1 (G.X k) fun x : mem_of_coordinate_extension D (G.MonotoneOrbitBounds k) =>
        b.equivFun.symm (fun j => (((x j).val / G.s : ℕ) : ℤ)))
  have hB : ∀ ω, basis_coordinate_size b (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) ≤ G.M (k + 1) / G.u := by
    intro ω
    simp only [basis_coordinate_size]
    refine Finset.sup_le fun j _ => ?_
    rw [NumberFieldResidues_1.basis_repr_equiv_fun_symm, Int.natAbs_natCast]
    have hx : (G.X k ω j).val < G.M (k + 1) * G.u :=
      (ZMod.val_lt (G.X k ω j)).trans_eq (by show G.MonotoneOrbitBounds k = _; rw [NumberFieldResidues_1.orbit_bound_eq_mul G k, mul_comm])
    rw [NumberFieldResidues_1.int_cast_scale_factorization G, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ((Nat.div_lt_iff_lt_mul (NumberFieldResidues_1.u_pos G)).2 hx).le
  have h := modular_shift_error_bound b hY hind hB
  have hu : (0 : ℝ) < G.u := by exact_mod_cast NumberFieldResidues_1.u_pos G
  have first_period_eq : (0 : ℝ) < G.M (k + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : ((G.M (k + 1) / G.u : ℕ) : ℝ) = (G.M (k + 1) : ℝ) / G.u :=
    Nat.cast_div (NumberFieldResidues_1.unit_factor_dvd_modulus G _) hu.ne'
  refine (FiniteMeasureModels.frame_matrix_congr fun ω => ?_).trans_le (h.trans (le_of_eq ?_))
  swap
  · rw [hc, mul_div_assoc, div_right_comm, div_self first_period_eq.ne', mul_one_div]
  rw [ne_eq, ne_eq, b.ext_elem_iff, b.ext_elem_iff]
  refine not_congr (forall_congr' fun j => ?_)
  clear h hind hB hY hc
  have hMk : G.M k = G.s * G.M (k + 1) := NumberFieldResidues_1.directional_succ_mul G hk
  have hW : b.repr (exists_uniform_adjoint_residual_bound b (G.X k ω) + (G.s : 𝓞 L) * G.exi_138 (k + 1) ω) j =
      (((G.X k ω j).val + G.s * (basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω) j).val : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, repr_lift_apply b, NumberFieldResidues_1.repr_nat_cast_mul,
      NumberFieldResidues_1.modular_coordinate_val_eq G (by omega : k + 1 ≤ G.n)]
    push_cast
    ring
  have h1 : b.repr (G.exi_138 k ω) j = ((((G.X k ω j).val + G.s * (basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω) j).val) % G.M k : ℕ) : ℤ) := by
    rw [NumberFieldResidues_1.successive_minor_residue_bound G hk ω, repr_lift_apply b,
      show ∀ t, basis_coordinates_mod b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl, hW,
      Int.cast_natCast, ZMod.val_natCast]
  have e2 : translate_coordinates b (basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j =
      (((basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ZMod (G.M (k + 1))) := by
    show (basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω) j) + ((b.repr (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j : ℤ) : ZMod (G.M (k + 1))) = _
    rw [NumberFieldResidues_1.basis_repr_equiv_fun_symm, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : b.repr (exists_uniform_adjoint_residual_bound b (translate_coordinates b (basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))))) j =
      ((((basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω) j).val + (G.X k ω j).val / G.s) % G.M (k + 1) : ℕ) : ℤ) := by
    rw [repr_lift_apply b, e2, ZMod.val_natCast]
  have h3 : b.repr (exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω)) + (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) j =
      (((basis_coordinates_mod b (G.M (k + 1)) (G.exi_138 (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, repr_lift_apply b, NumberFieldResidues_1.basis_repr_equiv_fun_symm]
    push_cast
    ring
  rw [h1, hW, h2, h3, Nat.cast_inj, Nat.cast_inj, ← not_iff_not, ← ne_eq, ← ne_eq,
    FiniteResidueRings.mod_ne_self_iff _ _ (Nat.pos_of_ne_zero (NeZero.ne _)),
    FiniteResidueRings.mod_ne_self_iff _ _ (Nat.pos_of_ne_zero (NeZero.ne _)), hMk]
  exact FiniteResidueRings.mul_le_add_mul_iff _ _ _ _ (NumberFieldResidues_1.scale_pos_1 G)

theorem small_basis_coordinates_mod {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    siegel_uniformization_1 (fun ω => basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.small (G.witt_root_polynomial_bounds c₀) k ω)) := by
  have h := (Indep.finite_polynomial_system_estimate (NumberFieldResidues_1.uniformization_of_lt G hk) (NumberFieldResidues_1.indep_next_small G c₀ hk)
    fun y : 𝓞 L => Equiv.addRight (basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.π k * y))).1
  convert h using 1
  funext ω
  rw [NumberFieldResidues_1.top_residue_val G _ hk ω, basis_coordinates_mod_lift_1 b, basis_coordinates_mod_add b, basis_coordinates_mod_lift_1 b]
  rfl

theorem small_set_preimage {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    (fun ω => exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.small (G.witt_root_polynomial_bounds c₀) k ω))) = G.small (G.witt_root_polynomial_bounds c₀) k := by
  funext ω
  rw [NumberFieldResidues_1.top_residue_val G _ hk ω, basis_coordinates_mod_lift_1 b]

theorem small_observable_relation (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    observable_relation (G.small (G.witt_root_polynomial_bounds c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) :=
  NumberFieldResidues_1.small_observable_relation G c₀ hk

theorem adjoint_residual_sum_le_inv {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    thi_100 (fun ω => G.small (G.witt_root_polynomial_bounds c₀) k ω ≠ exists_uniform_adjoint_residual_bound b (G.X k ω) + G.π k * G.small (G.witt_root_polynomial_bounds c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  have hind : Indep (G.X k) (fun ω => G.π k * G.small (G.witt_root_polynomial_bounds c₀) (k + 1) ω) :=
    (NumberFieldResidues_1.indep_next_small G c₀ hk).mono (FiniteMeasureModels.random_variable_relation_refl _)
      (FiniteMeasureModels.observable_relation_comp_1 (G.small (G.witt_root_polynomial_bounds c₀) (k + 1)) fun y => G.π k * y)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast NumberFieldResidues_1.u_pos G
  have hc1 : 1 ≤ c := G.law.one_le
  have hH := G.one_le_value
  obtain ⟨side, h_le_8100, h_arg_6952⟩ : ∃ side : ℕ, (∀ ω, basis_coordinate_size b (G.small (G.witt_root_polynomial_bounds c₀) (k + 1) ω) ≤ side) ∧
      c ^ 4 * G.prime_weight_2 * side * G.u ≤ G.MonotoneOrbitBounds k := by
    rcases Nat.lt_or_ge (k + 1) G.n with hlt | has_independent_restrictions
    · refine ⟨G.MonotoneOrbitBounds (k + 1), fun ω => ?_, ?_⟩
      · rw [NumberFieldResidues_1.top_residue_val G _ hlt ω]
        exact (residual_coordinate_size_lt b _).le
      · have e : (G.MonotoneOrbitBounds k : ℝ) = (G.u : ℝ) * ((G.MonotoneOrbitBounds (k + 1) : ℝ) * (G.u : ℝ)) := by
          rw [NumberFieldResidues_1.orbit_bound_succ G hlt, NumberFieldResidues_1.int_cast_scale_factorization G]
          push_cast
          ring
        rw [e]
        have h0 : (0 : ℝ) ≤ (G.MonotoneOrbitBounds (k + 1) : ℝ) * (G.u : ℝ) := by positivity
        calc c ^ 4 * G.prime_weight_2 * (G.MonotoneOrbitBounds (k + 1) : ℝ) * G.u = c ^ 4 * G.prime_weight_2 * ((G.MonotoneOrbitBounds (k + 1) : ℝ) * (G.u : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.MonotoneOrbitBounds (k + 1) : ℝ) * (G.u : ℝ)) := mul_le_mul_of_nonneg_right G.le_u h0
    · have analytic_bound_of_normalizer_reduction : k + 1 = G.n := by omega
      refine ⟨G.is_conjugate_at_level, fun ω => ?_, ?_⟩
      · rw [analytic_bound_of_normalizer_reduction, NumberFieldResidues_1.small_at_top    G]
        rcases hc with rfl | rfl
        · simp [IntegralBasisPrimeParameters.witt_root_polynomial_bounds, basis_coordinate_size]
        · simp only [IntegralBasisPrimeParameters.witt_root_polynomial_bounds, Int.cast_one, one_mul]
          exact (residual_coordinate_size_lt b _).le
      · have e : (G.MonotoneOrbitBounds k : ℝ) = (G.B₀ : ℝ) * (G.u : ℝ) := by
          rw [NumberFieldResidues_1.orbit_bound_last G         analytic_bound_of_normalizer_reduction]
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right G.scaled_prime_power_le hu.le
  have hB : ∀ ω, basis_coordinate_size b (G.π k * G.small (G.witt_root_polynomial_bounds c₀) (k + 1) ω) ≤ ⌊c ^ 3 * G.prime_weight_2 * side⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (basis_coordinate_size b (G.π k * G.small (G.witt_root_polynomial_bounds c₀) (k + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house (G.π k : L) * basis_coordinate_size b (G.small (G.witt_root_polynomial_bounds c₀) (k + 1) ω) :=
          G.law.basis_coordinate_size_mul_le _ _
      _ ≤ c ^ 3 * G.prime_weight_2 * side := by
          have h1 : (basis_coordinate_size b (G.small (G.witt_root_polynomial_bounds c₀) (k + 1) ω) : ℝ) ≤ side := by exact_mod_cast h_le_8100 ω
          have h2 := G.norm_embedding_le_mul_height_of_ne_zero k
          have h3 : 0 ≤ NumberField.house (G.π k : L) := NumberField.house_nonneg _
          gcongr
  have h := modular_shift_error_bound b (NumberFieldResidues_1.uniformization_of_lt G hk) hind hB
  refine (FiniteMeasureModels.frame_matrix_congr fun ω => ?_).trans_le (h.trans ?_)
  · rw [NumberFieldResidues_1.top_residue_val G _ hk ω, basis_coordinates_mod_add b, basis_coordinates_mod_lift_1 b]
    rfl
  · have hN : (0 : ℝ) < G.MonotoneOrbitBounds k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hfl : (⌊c ^ 3 * G.prime_weight_2 * side⌋₊ : ℝ) ≤ c ^ 3 * G.prime_weight_2 * side := Nat.floor_le (by positivity)
    have hcard : (Fintype.card D : ℝ)      ≤ c := G.law.card_le
    rw [div_le_div_iff₀ hN hu]
    calc (Fintype.card D : ℝ) * (⌊c ^      3 * G.prime_weight_2 * side⌋₊ : ℝ) * G.u ≤ c * (c ^ 3 * G.prime_weight_2 * side) * G.u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          exact mul_le_mul hcard hfl (by   positivity) (by linarith)
      _ = c ^ 4 * G.prime_weight_2 * side * G.u := by ring
      _ ≤ G.MonotoneOrbitBounds k := h_arg_6952
      _ = 1 * G.MonotoneOrbitBounds k := by ring

end IntegralBasisPrimeParameters
end com_125.Field
