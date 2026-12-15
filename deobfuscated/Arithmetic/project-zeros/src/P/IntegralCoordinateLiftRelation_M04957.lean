module
public import P.BasisCoordinatesMod_M45971
public import P.PrimePowerLiftConditionReindex_M74183
public import P.UniformizationCompBijective_M39734

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis

section Digits
variable {D : Type} [Fintype D]

def reduce_coordinates (add_le_pow_add_succ : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) : mem_of_coordinate_extension D add_le_pow_add_succ := fun j => (((x j).val : ℕ) : ZMod add_le_pow_add_succ)

def integral_coordinate_lift_1 (add_le_pow_add_succ v' : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) : D → ZMod v' := fun j => (((x j).val / add_le_pow_add_succ : ℕ) : ZMod v')

def change_coordinate_modulus (m0 M : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) : mem_of_coordinate_extension D M :=
  fun j => ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

def split_witt_coordinates (m0 M v : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) : (D → ZMod v) × mem_of_coordinate_extension D m0 :=
  (fun j => (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j => (((x j).val : ℕ) : ZMod m0))

def split_modular_coordinates (m0 M v₁ add_le_pow_add_succ : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) : (D → ZMod v₁) × mem_of_coordinate_extension D m0 :=
  (fun j => ((((reduce_coordinates add_le_pow_add_succ x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j => (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def lift_residue_coordinates_3 (b : Module.Basis D ℤ O) (m0 M : ℕ) {v : ℕ} (r : (D → ZMod v) × mem_of_coordinate_extension D m0) : O :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

def lift_split_residue (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v : ℕ} (r : (D → ZMod v) × mem_of_coordinate_extension D m0) : O :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace FiniteResidueSets

theorem reduce_lift_pair_identity (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (add_le_pow_add_succ v' : ℕ) [NeZero q] [NeZero add_le_pow_add_succ] [NeZero v']
    (hq : q = add_le_pow_add_succ * v') : Function.Bijective (fun x : mem_of_coordinate_extension D q => (reduce_coordinates add_le_pow_add_succ x, integral_coordinate_lift_1 add_le_pow_add_succ v' x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hlo_100 : 0 < add_le_pow_add_succ := Nat.pos_of_ne_zero (NeZero.ne add_le_pow_add_succ)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val : ℕ) : ZMod add_le_pow_add_succ) = (((y j).val : ℕ) : ZMod add_le_pow_add_succ) := congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / add_le_pow_add_succ : ℕ) : ZMod v') = (((y j).val / add_le_pow_add_succ : ℕ) : ZMod v') :=
      congrFun (congrArg Prod.snd h) j
    have e1 := mod_eq_of_zmod_cast_eq h1
    have e2 := mod_eq_of_zmod_cast_eq h2
    have hl : ∀ z : ZMod q, z.val < add_le_pow_add_succ * v' := fun z => hq ▸ ZMod.val_lt z
    rw [Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul hlo_100 (hl (x j))),
      Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul hlo_100 (hl (y j)))] at e2
    exact eq_of_mod_div_eq e1 e2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]

theorem split_coordinate_map_bijective (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : mem_of_coordinate_extension D q => (change_coordinate_modulus m0 M x, split_witt_coordinates m0 M v x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_mem_2487 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => nat_div_lt_of_lt_mul hm0 (Nat.mod_lt a h_mem_2487)
  have hc : ∀ z : ZMod q, z.val / (m0 * M) < v := fun z => nat_div_lt_of_lt_mul h_mem_2487 (hq ▸ ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / (m0 * M) : ℕ) : ZMod v) = (((y j).val / (m0 * M) : ℕ) : ZMod v) :=
      congrFun (congrArg (fun p => p.2.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := mod_eq_of_zmod_cast_eq h1
    have e2 := mod_eq_of_zmod_cast_eq h2
    have spe_100 := mod_eq_of_zmod_cast_eq h3
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    refine eq_of_mod_div_eq (k := m0 * M) (eq_of_mod_div_eq (k := m0) ?_ e1) e2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)]
    exact spe_100
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]
    ring

theorem modular_lift_pair_bijective (D : Type) [Fintype D] [DecidableEq D] {q add_le_pow_add_succ : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero add_le_pow_add_succ]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') :
    Function.Bijective (fun x : mem_of_coordinate_extension D q => (change_coordinate_modulus m0 M x, split_modular_coordinates m0 M v₁ add_le_pow_add_succ x, integral_coordinate_lift_1 add_le_pow_add_succ v' x)) := by
  subst hA hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_mem_2487 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hlo_100 : 0 < m0 * M * v₁ := Nat.mul_pos h_mem_2487 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => nat_div_lt_of_lt_mul hm0 (Nat.mod_lt a h_mem_2487)
  have hc : ∀ a : ℕ, a % (m0 * M * v₁) / (m0 * M) < v₁ := fun a => nat_div_lt_of_lt_mul h_mem_2487 (Nat.mod_lt a hlo_100)
  have ht : ∀ z : ZMod (m0 * M * v₁ * v'), z.val / (m0 * M * v₁) < v' := fun z =>
    nat_div_lt_of_lt_mul hlo_100 (ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((((x j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
        (((((y j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) :=
      congrFun (congrArg (fun p => p.2.1.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.1.2) h) j
    have h4 : (((x j).val / (m0 * M * v₁) : ℕ) : ZMod v') = (((y j).val / (m0 * M * v₁) : ℕ) : ZMod v') :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := mod_eq_of_zmod_cast_eq h1
    have e2 := mod_eq_of_zmod_cast_eq h2
    have spe_100 := mod_eq_of_zmod_cast_eq h3
    have finite_prime_condition_of_max_valuation_diff := mod_eq_of_zmod_cast_eq h4
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _)] at finite_prime_condition_of_max_valuation_diff
    have exists_normalized_moment_derivative : m0 ∣ m0 * M := Nat.dvd_mul_right m0 M
    have has_deriv_at_linear_mul_difference : m0 * M ∣ m0 * M * v₁ := Nat.dvd_mul_right (m0 * M) v₁
    have integral_polynomial_hypothesis_of_aux_conditions : (x j).val % (m0 * M) = (y j).val % (m0 * M) := by
      refine eq_of_mod_div_eq (k := m0) ?_ e1
      rw [Nat.mod_mod_of_dvd _ exists_normalized_moment_derivative, Nat.mod_mod_of_dvd _ exists_normalized_moment_derivative]
      exact spe_100
    have eval_zero_combination_eq_sq : (x j).val % (m0 * M * v₁) = (y j).val % (m0 * M * v₁) := by
      refine eq_of_mod_div_eq (k := m0 * M) ?_ e2
      rw [Nat.mod_mod_of_dvd _ has_deriv_at_linear_mul_difference, Nat.mod_mod_of_dvd _ has_deriv_at_linear_mul_difference]
      exact integral_polynomial_hypothesis_of_aux_conditions
    exact eq_of_mod_div_eq eval_zero_combination_eq_sq finite_prime_condition_of_max_valuation_diff
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    ring

end FiniteResidueSets

section Laws
variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' add_le_pow_add_succ q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero add_le_pow_add_succ] [NeZero q]

theorem split_lift_pair_identity (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') :
    Setoid.ker (split_witt_coordinates m0 M (v₁ * v') : mem_of_coordinate_extension D q → _) =
      Setoid.ker (fun x : mem_of_coordinate_extension D q => (split_modular_coordinates m0 M v₁ add_le_pow_add_succ x, integral_coordinate_lift_1 add_le_pow_add_succ v' x)) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_mem_2487 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hlo_100 : 0 < m0 * M * v₁ := Nat.mul_pos h_mem_2487 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have key : ∀ a b : ℕ, a < m0 * M * v₁ * v' → b < m0 * M * v₁ * v' →
      ((((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v'))) ↔
      (((((a : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
          (((b : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁)) ∧
        (((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')))) := by
    intro a b ha hb
    have hu : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) < v₁ * v' := fun c hc =>
      FiniteResidueSets.nat_div_lt_of_lt_mul h_mem_2487 (lt_of_lt_of_eq hc (by ring))
    have ht : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) / v₁ < v' := fun c hc => by
      rw [Nat.div_div_eq_div_mul]
      exact FiniteResidueSets.nat_div_lt_of_lt_mul hlo_100 hc
    simp only [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod,
      ← Nat.div_div_eq_div_mul a (m0 * M) v₁, ← Nat.div_div_eq_div_mul b (m0 * M) v₁,
      Nat.mod_eq_of_lt (hu a ha), Nat.mod_eq_of_lt (hu b hb), Nat.mod_eq_of_lt (ht a ha),
      Nat.mod_eq_of_lt (ht b hb)]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => FiniteResidueSets.eq_of_mod_div_eq h.1 h.2⟩
  have eigenvalue_valuation_eq_of_integral_left_mul : ∀ z : ZMod (m0 * M * v₁ * v'), z.val < m0 * M * v₁ * v' := fun z => ZMod.val_lt z
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  constructor
  · intro h
    exact Prod.ext
      (Prod.ext (funext fun j => ((key _ _ (eigenvalue_valuation_eq_of_integral_left_mul (x j)) (eigenvalue_valuation_eq_of_integral_left_mul (y j))).1 (congrFun (congrArg Prod.fst h) j)).1)
        (funext fun j => congrFun (congrArg Prod.snd h) j))
      (funext fun j => ((key _ _ (eigenvalue_valuation_eq_of_integral_left_mul (x j)) (eigenvalue_valuation_eq_of_integral_left_mul (y j))).1 (congrFun (congrArg Prod.fst h) j)).2)
  · intro h
    exact Prod.ext (funext fun j => (key _ _ (eigenvalue_valuation_eq_of_integral_left_mul (x j)) (eigenvalue_valuation_eq_of_integral_left_mul (y j))).2
        ⟨congrFun (congrArg (fun p => p.1.1) h) j, congrFun (congrArg Prod.snd h) j⟩)
      (funext fun j => congrFun (congrArg (fun p => p.1.2) h) j)

theorem integral_coordinate_lift_relation (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') {X : characteristic_locus → mem_of_coordinate_extension D q} (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 (exi_114 (fun ω => reduce_coordinates add_le_pow_add_succ (X ω)) (fun ω => integral_coordinate_lift_1 add_le_pow_add_succ v' (X ω))) := by
  exact FiniteResidueSets.uniformization_comp_bijective hX (FiniteResidueSets.reduce_lift_pair_identity D add_le_pow_add_succ v' hq)

theorem change_modulus_split_witt (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') {X : characteristic_locus → mem_of_coordinate_extension D q} (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 (exi_114 (fun ω => change_coordinate_modulus m0 M (X ω)) (fun ω => split_witt_coordinates m0 M (v₁ * v') (X ω))) := by
  exact FiniteResidueSets.uniformization_comp_bijective hX (FiniteResidueSets.split_coordinate_map_bijective D m0 M (v₁ * v') (by rw [hq, hA]; ring))

theorem change_modulus_split_modular (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') {X : characteristic_locus → mem_of_coordinate_extension D q} (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 (exi_114 (fun ω => change_coordinate_modulus m0 M (X ω)) (fun ω => split_modular_coordinates m0 M v₁ add_le_pow_add_succ (X ω))) := by
  have h3 := FiniteResidueSets.uniformization_comp_bijective hX (FiniteResidueSets.modular_lift_pair_bijective D m0 M v₁ v' hA hq)
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteResidueSets.uniformization_comp_bijective h3 (Equiv.prodAssoc _ _ _).symm.bijective)

theorem siegel_uniformization_split_lift (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') {X : characteristic_locus → mem_of_coordinate_extension D q} (hX : siegel_uniformization_1 X) :
    siegel_uniformization_1 (fun ω => (change_coordinate_modulus m0 M (X ω), split_modular_coordinates m0 M v₁ add_le_pow_add_succ (X ω), integral_coordinate_lift_1 add_le_pow_add_succ v' (X ω))) := by
  exact FiniteResidueSets.uniformization_comp_bijective hX (FiniteResidueSets.modular_lift_pair_bijective D m0 M v₁ v' hA hq)

variable {O : Type} [CommRing O]

theorem residue_lift_decomposition (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') (b : Module.Basis D ℤ O) (x : mem_of_coordinate_extension D q) :
    exists_uniform_adjoint_residual_bound b x = (m0 : O) * exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x) + lift_residue_coordinates_3 b m0 M (split_witt_coordinates m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_mem_2487 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold exists_uniform_adjoint_residual_bound lift_residue_coordinates_3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (x j).val = m0 * (change_coordinate_modulus m0 M x j).val +
      (((split_witt_coordinates m0 M (v₁ * v') x).1 j).val * (m0 * M) + ((split_witt_coordinates m0 M (v₁ * v') x).2 j).val) := by
    simp only [change_coordinate_modulus, split_witt_coordinates, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (FiniteResidueSets.nat_div_lt_of_lt_mul hm0 (Nat.mod_lt _ h_mem_2487)),
      Nat.mod_eq_of_lt (FiniteResidueSets.nat_div_lt_of_lt_mul h_mem_2487 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact FiniteResidueSets.nat_mixed_radix_decomposition m0 M _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem modular_lift_decomposition_1 (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') (b : Module.Basis D ℤ O) (x : mem_of_coordinate_extension D q) :
    exists_uniform_adjoint_residual_bound b (reduce_coordinates add_le_pow_add_succ x) = (m0 : O) * exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x) + lift_split_residue b m0 M v₁ (split_witt_coordinates m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_mem_2487 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold exists_uniform_adjoint_residual_bound lift_split_residue
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (reduce_coordinates (m0 * M * v₁) x j).val = m0 * (change_coordinate_modulus m0 M x j).val +
      (((split_witt_coordinates m0 M (v₁ * v') x).1 j).val % v₁ * (m0 * M) + ((split_witt_coordinates m0 M (v₁ * v') x).2 j).val) := by
    simp only [reduce_coordinates, change_coordinate_modulus, split_witt_coordinates, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (FiniteResidueSets.nat_div_lt_of_lt_mul hm0 (Nat.mod_lt _ h_mem_2487)),
      Nat.mod_eq_of_lt (FiniteResidueSets.nat_div_lt_of_lt_mul h_mem_2487 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact FiniteResidueSets.mod_mul_decomposition m0 M v₁ _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem lift_split_modular_coordinates (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') (b : Module.Basis D ℤ O) (x : mem_of_coordinate_extension D q) :
    exists_uniform_adjoint_residual_bound b (reduce_coordinates add_le_pow_add_succ x) = (m0 : O) * exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x) + lift_residue_coordinates_3 b m0 M (split_modular_coordinates m0 M v₁ add_le_pow_add_succ x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_mem_2487 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hlo_100 : 0 < m0 * M * v₁ := Nat.mul_pos h_mem_2487 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  unfold exists_uniform_adjoint_residual_bound lift_residue_coordinates_3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (reduce_coordinates (m0 * M * v₁) x j).val = m0 * (change_coordinate_modulus m0 M x j).val +
      (((split_modular_coordinates m0 M v₁ (m0 * M * v₁) x).1 j).val * (m0 * M) + ((split_modular_coordinates m0 M v₁ (m0 * M * v₁) x).2 j).val) := by
    simp only [reduce_coordinates, change_coordinate_modulus, split_modular_coordinates, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (FiniteResidueSets.nat_div_lt_of_lt_mul hm0 (Nat.mod_lt _ h_mem_2487)),
      Nat.mod_eq_of_lt (FiniteResidueSets.nat_div_lt_of_lt_mul h_mem_2487 (Nat.mod_lt _ hlo_100))]
    have h := FiniteResidueSets.nat_mixed_radix_decomposition m0 M ((x j).val % (m0 * M * v₁))
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁),
      Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m0 M).mul_right v₁)] at h
    exact h
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end Laws

section basis_coordinate_space
variable {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] {m0 v₁ q : ℕ}
  {M v' add_le_pow_add_succ : ι → ℕ} [NeZero m0] [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (add_le_pow_add_succ k)]
  [NeZero q]

theorem joint_uniformization_split_lift (hA : ∀ k, add_le_pow_add_succ k = m0 * M k * v₁) (hq : ∀ k, q = add_le_pow_add_succ k * v' k) {X : ι → characteristic_locus → mem_of_coordinate_extension D q}
    (hX : siegel_uniformization_1 (fun ω k => X k ω)) :
    siegel_uniformization_1 (fun ω (k : ι) => ((reduce_coordinates (add_le_pow_add_succ k) (X k ω), integral_coordinate_lift_1 (add_le_pow_add_succ k) (v' k) (X k ω)) :
      mem_of_coordinate_extension D (add_le_pow_add_succ k) × (D → ZMod (v' k)))) := by
  exact FiniteResidueSets.uniformization_comp_bijective hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (FiniteResidueSets.reduce_lift_pair_identity D (add_le_pow_add_succ k) (v' k) (hq k))).bijective

theorem joint_uniformization_witt_coordinates (hA : ∀ k, add_le_pow_add_succ k = m0 * M k * v₁) (hq : ∀ k, q = add_le_pow_add_succ k * v' k) {X : ι → characteristic_locus → mem_of_coordinate_extension D q}
    (hX : siegel_uniformization_1 (fun ω k => X k ω)) :
    siegel_uniformization_1 (fun ω (k : ι) => ((change_coordinate_modulus m0 (M k) (X k ω), split_witt_coordinates m0 (M k) (v₁ * v' k) (X k ω)) :
      mem_of_coordinate_extension D (M k) × ((D → ZMod (v₁ * v' k)) × mem_of_coordinate_extension D m0))) := by
  exact FiniteResidueSets.uniformization_comp_bijective hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (FiniteResidueSets.split_coordinate_map_bijective D m0 (M k) (v₁ * v' k) (by rw [hq k, hA k]; ring))).bijective

end basis_coordinate_space

end com_125.Field
