import Mathlib

noncomputable section

open Polynomial Finset Function
open scoped Classical

namespace w_arith.AbsoluteValueData

structure SublatticeShiftAndTailConditions {L : Type} [Field L] (v : AbsoluteValue L ℝ) : Prop where
  exists_adic_ultraproduct_field : IsNonarchimedean v
  nat : ∀ m : ℕ, m ≠ 0 → v (m : L) = 1

section Points
variable {L ι : Type} [Field L] [Fintype ι] (v : AbsoluteValue L ℝ) (B : ι → L)

def coordinate_pow_mem_of_homogeneous_system (r : ι → L) (z : L) : L := ∑ p, r p / (z - B p)
def localization_relation_of_weighted_sum_eq_zero (z : L) : ℝ := ⨅ p, v (z - B p)
def projective_point_field_condition (r : ι → L) (κ : ℝ) : Prop := ∀ z, (∀ p, z ≠ B p) → v (coordinate_pow_mem_of_homogeneous_system B r z) * localization_relation_of_weighted_sum_eq_zero v B z ^ 2 ≤ κ
def field_family_condition (β : ι → L) : Prop := ∀ p q, v (β p - β q) ≤ v (B p - B q)
end Points

def polynomial_family_scalar {L : Type} [Field L] {e : ℕ} (f : L[X]) (g : Fin e → L[X]) : L :=
  (Matrix.of fun (i j : Fin (e + 2)) =>
    ((Fin.cons (1 - derivative f) (Fin.cons (f - X * derivative f) g : Fin (e + 1) → L[X]) :
      Fin (e + 2) → L[X]) i).coeff j).det

structure FiniteCoordinateOrbit (L : Type) [Field L] (e n : ℕ) where
  f : L[X]
  x : ZMod n → L
  pos : 1 ≤ e
  two : 2 ≤ n
  deg : f.natDegree = e + 1
  inj : Injective x
  step : ∀ a, f.eval (x a) = x (a + 1)

namespace FiniteCoordinateOrbit
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : FiniteCoordinateOrbit L e n)

def aev_100 (a : ZMod n) : L := (derivative Z.f).eval (Z.x a)
def encard_ge_of_short_vector : L := ∏ a, Z.aev_100 a
def Tangent_1 (g : L[X]) (β : ZMod n → L) : Prop :=
  g.natDegree ≤ e + 1 ∧ ∀ a, β (a + 1) = g.eval (Z.x a) + Z.aev_100 a * β a
def valuation_coeff_le_of_vandermonde (S : Finset (ZMod n)) : L := ∏ a ∈ S, ∏ b ∈ S with a.val < b.val, (Z.x a - Z.x b)
def com_108 (p : ZMod n × Finset (ZMod n)) : Finset (ZMod n) := ((univ \ p.2).erase p.1).erase (p.1 + 1)
def exists_s_integer_to_valuation_subring (p : ZMod n × Finset (ZMod n)) : L := Z.valuation_coeff_le_of_vandermonde p.2 * ∏ t ∈ com_108 p, Z.aev_100 t
end FiniteCoordinateOrbit

def residue_subset_pairs (e n : ℕ) [NeZero n] : Finset (ZMod n × Finset (ZMod n)) :=
  {p | #p.2 = e + 1 ∧ p.1 ∉ p.2 ∧ p.1 + 1 ∉ p.2}
def zmod_finset_condition (e n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0, S) ∈ residue_subset_pairs e n ∧ (Even n → ∃ j ∈ S, j + (n / 2 : ℕ) ∈ S)
def weighted_norm_mul_le (e n : ℕ) [NeZero n] : ℕ := #(residue_subset_pairs e n) * (n + 1)

namespace FiniteCoordinateOrbit
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : FiniteCoordinateOrbit L e n) (v : AbsoluteValue L ℝ)

def exists_aeval_compatible_specialization (S : Finset (ZMod n)) : L :=
  (∏ j, Z.exists_s_integer_to_valuation_subring (j, S.image (· + j))) * (1 - Z.encard_ge_of_short_vector⁻¹) ^ (n - (e + 3))
def exists_scaled_comparison_maps (S : Finset (ZMod n)) : L := Z.exists_aeval_compatible_specialization S ^ #(residue_subset_pairs e n) * ∏ p ∈ residue_subset_pairs e n, Z.exists_s_integer_to_valuation_subring p
def o153732 (a : ZMod n) : ℝ := ⨅ b : {b // b ≠ a}, v (Z.x a - Z.x b)
def quadruple_pair_condition : Prop := (∀ k, v (Z.f.coeff k) ≤ 1) ∧ v Z.f.leadingCoeff = 1 ∧ (∀ a, v (Z.x a) ≤ 1) ∧
  ∀ a b, a ≠ b → v (Z.x a - Z.x b) = 1
end FiniteCoordinateOrbit

structure SeparatedCriticalValues (L : Type) [Field L] (e n : ℕ) extends FiniteCoordinateOrbit L e n where
  c : Fin e → L
  split : derivative f = C ((e + 1 : ℕ) * f.leadingCoeff) * ∏ j, (X - C (c j))
  exists_uniform_weight_relation : Injective (Sum.elim x fun j => f.eval (c j))

namespace SeparatedCriticalValues
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : SeparatedCriticalValues L e n) (v : AbsoluteValue L ℝ)

def B : ZMod n ⊕ Fin e → L := Sum.elim Z.x fun j => Z.f.eval (Z.c j)
def ext (g : L[X]) (β : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim β fun j => g.eval (Z.c j)
def push (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim (fun a => r (a - 1) / Z.aev_100 (a - 1))
  fun j => coordinate_pow_mem_of_homogeneous_system Z.x r (Z.c j) / (derivative (derivative Z.f)).eval (Z.c j)
def extend_residue_family (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim r 0 - Z.push r
def integral_extension_element : L := ∏ i, ∏ j with i < j, (Z.c i - Z.c j)
def mab_100 (j : Fin e) : ℝ :=
  ⨅ p : {p : ZMod n ⊕ Fin e // ∀ i, p = Sum.inr i → i < j}, v (Z.B (Sum.inr j) - Z.B p)
def expansion_of_width_one (z : L) (s : ℝ) : ℝ := v Z.f.leadingCoeff * ∏ j, max s (v (z - Z.c j))
def rational_functions_take_values_comp_spec (z : L) (s : ℝ) : ℝ := s * Z.expansion_of_width_one v z s
def absolute_value_cutoff (z : L) (s : ℝ) : ℕ := #{j | v (z - Z.c j) ≤ s}
def bound : ℝ := v Z.f.leadingCoeff ^ 2 * (∏ j, Z.mab_100 v j) / (v Z.encard_ge_of_short_vector * v Z.integral_extension_element)
def local_exponent_sum_sub_correction (p : ZMod n × Finset (ZMod n)) : ℝ :=
  Z.expansion_of_width_one v (Z.x p.1) (v (Z.x p.1 - Z.x (p.1 + 1))) * ∏ t ∈ FiniteCoordinateOrbit.com_108 p, Z.expansion_of_width_one v (Z.x t) (Z.o153732 v t)
def ultrafilter_bounded (S : Finset (ZMod n)) : Prop := ∀ a s, 0 < s →
  #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.absolute_value_cutoff v (Z.x a) s ∨ #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.absolute_value_cutoff v (Z.x a) s + 1
def Top (r : ZMod n → L) (M : ℝ) (a : ZMod n) (s : ℝ) : Prop :=
  0 < s ∧ ∃ z, v (z - Z.x a) = s ∧ localization_relation_of_weighted_sum_eq_zero v Z.x z = s ∧ v (coordinate_pow_mem_of_homogeneous_system Z.x r z) * s ^ 2 = M
structure SquareCornerBounds (r : ZMod n → L) (M : ℝ) : Prop where
  sum : ∑ a, r a = 0
  small : projective_point_field_condition v Z.x r M
  etale_solution_of_valuation_le : ∃ κ, 0 ≤ κ ∧ κ < M ∧ projective_point_field_condition v Z.B (Z.extend_residue_family r) κ
structure ProjectiveKobayashiChain (inv_product_pos_and_le_inv_mul_pow : ZMod n → ℝ) : Prop where
  val : ∀ a, ∃ s : L, s ≠ 0 ∧ v s = inv_product_pos_and_le_inv_mul_pow a
  step : ∀ a, Z.rational_functions_take_values_comp_spec v (Z.x a) (inv_product_pos_and_le_inv_mul_pow a) = inv_product_pos_and_le_inv_mul_pow (a + 1)
  trace_minimizer_condition : ∃ a, 0 < Z.absolute_value_cutoff v (Z.x a) (inv_product_pos_and_le_inv_mul_pow a)
structure Integral (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  pair : ∀ a b, a ≠ b → ∃ z : ℤ, v (Z.x a - Z.x b) = q ^ z
  aev_100 : ∀ a, ∃ z : ℤ, v (Z.aev_100 a) = q ^ z
  expansion_of_width_one : ∀ a b, a ≠ b → ∃ z : ℤ, Z.expansion_of_width_one v (Z.x a) (v (Z.x a - Z.x b)) = q ^ z
structure Place_1 (q W : ℝ) : Prop where
  inertia_action_of_finite_order : SublatticeShiftAndTailConditions v
  three : 2 ≤ e
  long : e + 3 ≤ n
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  int : Z.Integral v q
  eventually_norm_sub_fderiv_le_second_variable : ∃ t : L, v t = q
  pow : ∃ z : ℤ, W = q ^ z
  le : W ≤ Z.bound v
  good : Z.quadruple_pair_condition v → W ≤ q
def size (W : ℝ) (p : ZMod n × Finset (ZMod n)) : ℝ :=
  W * v (Z.valuation_coeff_le_of_vandermonde p.2) * ∏ t ∈ FiniteCoordinateOrbit.com_108 p, Z.expansion_of_width_one v (Z.x t) (Z.o153732 v t)
def measure_parameter_condition (q : ℝ) (m : ℕ) : Prop := m ∣ n ∧ e + 1 ≤ m ∧ m < n ∧ (∀ a, v (Z.x a) ≤ 1) ∧ (∀ a, v (Z.aev_100 a) = 1) ∧
  (∀ a b, v (Z.x a - Z.x b) < 1 ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧ v (Z.encard_ge_of_short_vector - 1) ≤ q ^ (n / m)
end SeparatedCriticalValues

end w_arith.AbsoluteValueData
