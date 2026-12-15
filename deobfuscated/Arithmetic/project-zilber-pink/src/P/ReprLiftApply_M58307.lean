module
public import P.FiniteSystemHypotheses_M24065
public import P.UniformizationRowSum_M31066
public import P.DistLeOfRareResidueError_M93241
public import P.ExistsLipschitzRemainder_M12605

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis FiniteMeasureModels

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace PrimeDistribution_5

theorem uniform_single_coordinate {Γ : Type} [Fintype Γ] {Z : characteristic_locus → Γ} (h : siegel_uniformization_1 Z) : siegel_uniformization_1 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact FiniteMeasureModels.siegel_uniformization_comp_equiv h e

theorem frame_matrix_mul_apply_mono_1 {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

theorem frame_measure_nonneg (A : characteristic_locus → Prop) : 0 ≤ thi_100 A := by
  unfold thi_100
  exact measureReal_nonneg

theorem repr_lift_apply (b : Module.Basis D ℤ O) {q : ℕ} (x : mem_of_coordinate_extension D q) (j : D) :
    b.repr (exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  rw [exists_uniform_adjoint_residual_bound, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem basis_coordinate_size_mul_le_1 (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] (n : ℕ) (y : mem_of_coordinate_extension D q) :
    basis_coordinate_size b (((n : ℤ) : O) * exists_uniform_adjoint_residual_bound b y) ≤ n * q := by
  unfold basis_coordinate_size
  refine Finset.sup_le fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, repr_lift_apply, smul_eq_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ZMod.val_lt _).le

end PrimeDistribution_5

theorem exists_local_uniform_joint_extension (q₁ specialize_first_variable : ℕ) [NeZero q₁] [NeZero specialize_first_variable] :
    ∃ (X : characteristic_locus → mem_of_coordinate_extension D q₁) (Y : characteristic_locus → mem_of_coordinate_extension D specialize_first_variable), siegel_uniformization_1 (exi_114 X Y) ∧ Loc (exi_114 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := finsupp_dual_coordinate_relation (mem_of_coordinate_extension D q₁ × mem_of_coordinate_extension D specialize_first_variable) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem uniform_translate_coordinates_mul (b : Module.Basis D ℤ O) {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable] {X : characteristic_locus → mem_of_coordinate_extension D q₁}
    {Y : characteristic_locus → mem_of_coordinate_extension D specialize_first_variable} (h : siegel_uniformization_1 (exi_114 X Y)) (k : O) :
    siegel_uniformization_1 (fun o => translate_coordinates b (X o) (k * exists_uniform_adjoint_residual_bound b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := uniform_pair_iff.mp h
  exact (Indep.finite_polynomial_system_estimate hX hXY fun y => Equiv.addRight (basis_coordinates_mod b q₁ (k * exists_uniform_adjoint_residual_bound b y))).1

theorem translated_coordinates_residue_bound (b : Module.Basis D ℤ O) {q₁ specialize_first_variable : ℕ} {X : characteristic_locus → mem_of_coordinate_extension D q₁} {Y : characteristic_locus → mem_of_coordinate_extension D specialize_first_variable}
    (h : Loc (exi_114 X Y)) (k : O) :
    Loc (fun o => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X o) (k * exists_uniform_adjoint_residual_bound b (Y o)))) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun x y hxy => ?_⟩
  have he := hI hxy
  simp only [exi_114, Prod.mk.injEq] at he
  simp only [he.1, he.2]

theorem uniform_residue_of_unit_coordinate (b : Module.Basis D ℤ O) {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable]
    {X : characteristic_locus → mem_of_coordinate_extension D q₁} {Y : characteristic_locus → mem_of_coordinate_extension D specialize_first_variable} (hXY : siegel_uniformization_1 (exi_114 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (h_loc_22842 : m ≤ specialize_first_variable) :
    ∃ E₆ E' : characteristic_locus → ZMod m, siegel_uniformization_1 (exi_114 E₆ E') ∧
      Indep E' (exi_114 (fun o => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X o) (6 * exists_uniform_adjoint_residual_bound b (Y o)))) E₆) ∧
      thi_100 (fun ω => E₆ ω ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      thi_100 (fun ω => E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω))) ≤ (m : ℝ) / specialize_first_variable := by
  classical
  obtain ⟨hX, hY, h_loc_3972⟩ := uniform_pair_iff.mp hXY
  set Z : characteristic_locus → mem_of_coordinate_extension D q₁ := fun o => translate_coordinates b (X o) (6 * exists_uniform_adjoint_residual_bound b (Y o)) with h_arg_7554
  have int_109 : siegel_uniformization_1 Z ∧ Indep Z Y := Indep.finite_polynomial_system_estimate hX h_loc_3972 fun y => Equiv.addRight (basis_coordinates_mod b q₁ (6 * exists_uniform_adjoint_residual_bound b y))
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_mem_1416, h_le_784, hind, hlo_101⟩ :=
    uniform_basis_residue (σ := Unit) b ρ hρ (q := fun _ => q₁) (X := fun _ => Z)
      (PrimeDistribution_5.uniform_single_coordinate int_109.1) hY.1 (int_109.2.mono (fun ω ω' e => funext fun _ => e) (FiniteMeasureModels.random_variable_relation_refl Y))
      (fun _ => hm₁)
  have h_ne_zero_670 : siegel_uniformization_1 (E ()) := by
    have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h_le_784 (Equiv.funUnique Unit (ZMod m × Θ ()))
    exact (uniform_pair_iff.mp h1).1
  have hYW : Indep Y (exi_114 Z (E ())) := by
    refine hind.symm.mono (FiniteMeasureModels.random_variable_relation_refl Y) ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrFun e.1 ()) (congrFun e.2.1 ())
  obtain ⟨scale_eq_1, _, _, _, E', Q', exists_weight_space_decomposition, -, h_loc_20523, h_arg_14162, h_inj_21, h_loc_12056⟩ :=
    uniform_basis_residue (σ := Unit) b ρ hρ (q := fun _ => specialize_first_variable) (X := fun _ => Y)
      (PrimeDistribution_5.uniform_single_coordinate hY) (int_109.1.1.exi_114 h_ne_zero_670.1)
      (hYW.mono (fun ω ω' e => funext fun _ => e) (FiniteMeasureModels.random_variable_relation_refl _)) (fun _ => h_loc_22842)
  have hle_121 : siegel_uniformization_1 (E' ()) := by
    have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv h_arg_14162 (Equiv.funUnique Unit (ZMod m × scale_eq_1 ()))
    exact (uniform_pair_iff.mp h1).1
  have h_loc_19428 : observable_relation (E' ()) (fun o => ((fun _ : Unit => Y o), (fun α => E' α o), (fun α => Q' α o))) := by
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact congrFun e.2.1 ()
  have h_loc_19911 : Indep (E' ()) (exi_114 (fun o => exists_uniform_adjoint_residual_bound b (Z o)) (E ())) := by
    refine h_inj_21.mono h_loc_19428 ?_
    intro ω ω' e
    simp only [exi_114, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1], e.2⟩
  have h_ne_zero_575 : Indep (E ()) (E' ()) :=
    (h_inj_21.mono h_loc_19428 (FiniteMeasureModels.coordinate_pair_relation Z (E ()))).symm
  refine ⟨E (), E' (), uniform_pair_iff.mpr ⟨h_ne_zero_670, hle_121, h_ne_zero_575⟩, h_loc_19911, ?_, ?_⟩
  · refine le_trans (PrimeDistribution_5.frame_matrix_mul_apply_mono_1 (B := fun o => Z o ≠ dec () (E () o, Q () o)) fun ω h he => h ?_) (hlo_101 ())
    show E () ω = ρ (exists_uniform_adjoint_residual_bound b (Z ω))
    rw [he, h_mem_1416]
  · refine le_trans (PrimeDistribution_5.frame_matrix_mul_apply_mono_1 (B := fun o => Y o ≠ exists_weight_space_decomposition () (E' () o, Q' () o)) fun ω h he => h ?_) (h_loc_12056 ())
    rw [he, h_loc_20523]

theorem residue_character_comparison (b : Module.Basis D ℤ O) {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable]
    {X : characteristic_locus → mem_of_coordinate_extension D q₁} {Y : characteristic_locus → mem_of_coordinate_extension D specialize_first_variable} (hXY : siegel_uniformization_1 (exi_114 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : characteristic_locus → ZMod m} (v : ℕ) (wed_100 : v ≤ 6) :
    thi_100 (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠
             ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))))) ≤
      thi_100 (fun ω => E₆ ω ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω))))) +
        thi_100 (fun ω => E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω))) + 12 * Fintype.card D * (specialize_first_variable : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, h_loc_3972⟩ := uniform_pair_iff.mp hXY
  have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have wrap : ∀ n : ℕ, n ≤ 6 → thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (((n : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))) ≠
      exists_uniform_adjoint_residual_bound b (X ω) + ((n : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω)) ≤ 6 * Fintype.card D * (specialize_first_variable : ℝ) / q₁ := by
    intro n hn
    refine (modular_shift_error_bound b hX (t := fun ω => ((n : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))
      (h_loc_3972.mono (FiniteMeasureModels.random_variable_relation_refl X) fun ω ω' e => by simp only [e]) (B := n * specialize_first_variable)
      fun ω => PrimeDistribution_5.basis_coordinate_size_mul_le_1 b n (Y ω)).trans ?_
    rw [div_le_div_iff_of_pos_right hq]
    push_cast
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ (Fintype.card D : ℝ) * specialize_first_variable := by positivity
    nlinarith
  have abv_100 : (((6 : ℕ) : ℤ) : O) = 6 := by norm_num
  have exponent_table := wrap 6 le_rfl
  simp only [abv_100] at exponent_table
  have stable_under_fiber_extension := wrap v wed_100
  have key : ∀ ω, ¬(E₆ ω ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω)))) ∨ E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω))) →
      ¬(exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω))) ≠ exists_uniform_adjoint_residual_bound b (X ω) + 6 * exists_uniform_adjoint_residual_bound b (Y ω) ∨
        exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))) ≠ exists_uniform_adjoint_residual_bound b (X ω) + ((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω)) →
      ¬(E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))))) := by
    intro ω hBC hW
    push_neg at hBC hW ⊢
    rw [hW.2, hBC.1, hW.1, hBC.2]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [Nat.cast_sub wed_100]
    push_cast
    ring
  have h1 := Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover key
  have h2 := Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover
    (A := fun ω => E₆ ω ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω)))) ∨ E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω)))
    (B := fun ω => E₆ ω ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω)))))
    (C := fun ω => E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω))) fun ω hb hc h => h.elim hb hc
  have h3 := Ari_102.PrimeLocalAnalysis.ResidueSums.measure_le_add_of_cover
    (A := fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω))) ≠ exists_uniform_adjoint_residual_bound b (X ω) + 6 * exists_uniform_adjoint_residual_bound b (Y ω) ∨
        exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))) ≠ exists_uniform_adjoint_residual_bound b (X ω) + ((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))
    (B := fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω))) ≠ exists_uniform_adjoint_residual_bound b (X ω) + 6 * exists_uniform_adjoint_residual_bound b (Y ω))
    (C := fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))) ≠ exists_uniform_adjoint_residual_bound b (X ω) + ((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))
    fun ω hb hc h => h.elim hb hc
  have h_loc_20796 : 12 * (Fintype.card D : ℝ) * specialize_first_variable / q₁ =
      6 * Fintype.card D * (specialize_first_variable : ℝ) / q₁ + 6 * Fintype.card D * (specialize_first_variable : ℝ) / q₁ := by ring
  linarith

theorem trace_residue_comparison (b : Module.Basis D ℤ O) {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable]
    {X : characteristic_locus → mem_of_coordinate_extension D q₁} {Y : characteristic_locus → mem_of_coordinate_extension D specialize_first_variable} (hXY : siegel_uniformization_1 (exi_114 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : characteristic_locus → ZMod m} (hE : siegel_uniformization_1 (exi_114 E₆ E')) {τ : ℝ}
    (hτ : thi_100 (fun ω => E₆ ω ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω))))) +
      thi_100 (fun ω => E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω))) + 12 * Fintype.card D * (specialize_first_variable : ℝ) / q₁ ≤ τ) (v : ℕ) (wed_100 : v ≤ 6) :
    observable_pair_condition ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (((v : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω)))) := by
  obtain ⟨abv_100, -, h_ne_zero_575⟩ := uniform_pair_iff.mp hE
  have hu := (Indep.finite_polynomial_system_estimate abv_100 h_ne_zero_575 fun e => Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1
  exact ⟨PrimeDistribution_5.uniform_single_coordinate hu, fun _ => (residue_character_comparison b hXY ρ v wed_100).trans hτ⟩

theorem uniform_prime_power_residue (b : Module.Basis D ℤ O) {q₁ specialize_first_variable : ℕ} [NeZero q₁] [NeZero specialize_first_variable]
    {X : characteristic_locus → mem_of_coordinate_extension D q₁} {Y : characteristic_locus → mem_of_coordinate_extension D specialize_first_variable} (hXY : siegel_uniformization_1 (exi_114 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : characteristic_locus → ZMod ((P : ℕ) ^ 1)} (hE : siegel_uniformization_1 (exi_114 E₆ E'))
    (hind : Indep E' (exi_114 (fun o => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X o) (6 * exists_uniform_adjoint_residual_bound b (Y o)))) E₆)) {τ : ℝ}
    (hτ : thi_100 (fun ω => E₆ ω ≠ ρ (exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω))))) +
      thi_100 (fun ω => E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω))) + 12 * Fintype.card D * (specialize_first_variable : ℝ) / q₁ ≤ τ) :
    observable_pair_condition ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) (6 * exists_uniform_adjoint_residual_bound b (Y ω))))
          (fun (_ : Unit) ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X ω) ((((2 : ℕ) : ℤ) : O) * exists_uniform_adjoint_residual_bound b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (exi_114 (fun o (_ : Unit) => exists_uniform_adjoint_residual_bound b (translate_coordinates b (X o) (6 * exists_uniform_adjoint_residual_bound b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
  have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4
  set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with hu
  have h_lt_332 : (u : ZMod ((P : ℕ) ^ 1)) = 4 := by
    rw [hu, ZMod.coe_unitOfCoprime]
    norm_num
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, c⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← h_lt_332, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← h_lt_332, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have h_loc_892 : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (exi_114 E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [h_loc_892]
    exact FiniteMeasureModels.siegel_uniformization_comp_equiv hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := PrimeDistribution_5.frame_measure_nonneg (fun ω => E' ω ≠ ρ (exists_uniform_adjoint_residual_bound b (Y ω)))
      have h2 : (0 : ℝ) ≤ 12 * Fintype.card D * (specialize_first_variable : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (residue_character_comparison b hXY ρ (E₆ := E₆) (E' := E') 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      have h42 : (((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1))) = 4 := by norm_num
      rw [h42] at h
      exact h
  ·
    obtain ⟨-, h', -⟩ := uniform_pair_iff.mp hE
    have h_loc_20222 := (Indep.finite_polynomial_system_estimate h' hind fun w => (Units.mulLeft u).trans (Equiv.subLeft w.2)).2
    refine h_loc_20222.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [Equiv.trans_apply, Units.mulLeft_apply, Equiv.subLeft_apply, h_lt_332] at h
      exact h
    · intro ω ω' h
      simp only [exi_114, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem residue_family_congruence {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {m : ℕ}
    [NeZero m] {f : O → ZMod m} {τ : ℝ} {E : σ → characteristic_locus → ZMod m} {E' : σ' → characteristic_locus → ZMod m}
    {V : σ → characteristic_locus → O} {V' : σ' → characteristic_locus → O} (h : observable_pair_condition f τ (Sum.elim E E') (Sum.elim V V')) :
    observable_pair_condition f τ E V :=
  ⟨uniform_comp_injective (i := Sum.inl) Sum.inl_injective h.1, fun α => h.2 (Sum.inl α)⟩

theorem exists_coordinate_translation (b : Module.Basis D ℤ O) {q₀ q' : ℕ} [NeZero q₀] [NeZero q']
    {X : characteristic_locus → mem_of_coordinate_extension D q₀} {Y : characteristic_locus → mem_of_coordinate_extension D q'} (h : siegel_uniformization_1 (exi_114 X Y)) (k : O) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g X = (fun o => translate_coordinates b (X o) (-k * exists_uniform_adjoint_residual_bound b (Y o))) ∧ prime_power_lift_condition_reindex g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := uniform_pair_iff.mp h
  obtain ⟨g, hg, h_loc_2516⟩ := exists_reindex_of_indep hX hXY fun y => Equiv.addRight (basis_coordinates_mod b q₀ (-k * exists_uniform_adjoint_residual_bound b y))
  exact ⟨g, hg, h_loc_2516⟩

end com_125.Field
