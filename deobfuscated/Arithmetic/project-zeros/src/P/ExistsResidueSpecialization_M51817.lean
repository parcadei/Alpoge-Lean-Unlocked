module

public import P.ExistsUniformAdjointResidualBound_M22030
public import P.ExistsUniformTraceBound_M27058

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field

structure rational_scale_bound where
  P : ℕ
  w : ℕ
  υ : ℕ
  a : ℕ
  r : ℕ
  nilpotent_period_map_det_norm_criterion : ℕ
  two_le_modulus : 2 ≤ P
  weight_pos_1 : 0 < w
  one_le_rank : 1 ≤ r
  matrix_quantity_pos : 0 < nilpotent_period_map_det_norm_criterion

namespace rational_scale_bound

variable (S : rational_scale_bound)

def Ω : ℕ := S.P ^ S.r * S.w

def N (j : ℕ) : ℕ := S.Ω * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def residue_specialization_index (j : ℕ) : ℕ := S.P ^ (S.r - 1) * S.w * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def weighted_residue_transform : ℕ := S.P ^ (S.a + S.r * (S.υ + 1))

instance prime_modulus_ne_zero : NeZero S.P := ⟨by have := S.two_le_modulus; omega⟩

instance base_modulus_ne_zero : NeZero S.Ω := ⟨(Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.weight_pos_1).ne'⟩

instance level_size_ne_zero (j : ℕ) : NeZero (S.N j) :=
  ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne S.Ω)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance residue_index_ne_zero (j : ℕ) : NeZero (S.residue_specialization_index j) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.weight_pos_1) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance residue_transform_ne_zero : NeZero S.weighted_residue_transform := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

instance matrix_modulus_ne_zero : NeZero S.nilpotent_period_map_det_norm_criterion := ⟨S.matrix_quantity_pos.ne'⟩

instance prime_power_ne_zero (k : ℕ) : NeZero (S.P ^ k) := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

end rational_scale_bound

variable {D : Type} [Fintype D] [DecidableEq D]

structure invariant_pair_family (S : rational_scale_bound) (D : Type) [Fintype D] [DecidableEq D] where
  indexed_characteristic_locus : characteristic_locus → mem_of_coordinate_extension D S.Ω
  V : characteristic_locus → mem_of_coordinate_extension D S.weighted_residue_transform
  A : characteristic_locus → (j : Fin S.r) → mem_of_coordinate_extension D (S.N (j + 1))
  U : characteristic_locus → Fin S.r → mem_of_coordinate_extension D S.nilpotent_period_map_det_norm_criterion
  eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω => (indexed_characteristic_locus ω, V ω, A ω, U ω)

def change_residue_modulus (q : ℕ) {n : ℕ} (x : mem_of_coordinate_extension D n) : mem_of_coordinate_extension D q := fun c => (((x c).val : ℕ) : ZMod q)

def coe_div_1 (P m : ℕ) {n : ℕ} (x : mem_of_coordinate_extension D n) : mem_of_coordinate_extension D m := fun c => (((x c).val / P : ℕ) : ZMod m)

def root_weight_of_positive_form (j : ℕ) : ℤ := (-1) ^ j

def filtered_sign_index (P : ℕ) (j : ℕ) (a T : ℤ) : ℤ :=
  if Even j then (T + a % P) % P - a % P else a % P - (a % P - T) % P

namespace invariant_pair_family

variable {S : rational_scale_bound} (L : invariant_pair_family S D)

def level_integer_value (j : ℕ) (ω : characteristic_locus) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((L.V ω c).val : ℤ)
  else if h : j ≤ S.r then ((L.A ω ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def T : ℕ → characteristic_locus → D → ℤ
  | 0 => fun ω c => ((L.indexed_characteristic_locus ω c).val : ℤ)
  | j + 1 => fun ω c => (T j ω c - filtered_sign_index S.P j (L.level_integer_value j ω c) (T j ω c)) / S.P

def X (j : ℕ) : characteristic_locus → mem_of_coordinate_extension D (S.N j) := fun ω c => ((L.level_integer_value j ω c + root_weight_of_positive_form j * L.T j ω c : ℤ) : ZMod (S.N j))

def X' (j : ℕ) : characteristic_locus → mem_of_coordinate_extension D (S.N j) := fun ω c =>
  L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j))

def δ (j : ℕ) : characteristic_locus → mem_of_coordinate_extension D S.P := fun ω c => ((L.level_integer_value j ω c + root_weight_of_positive_form j * L.T j ω c : ℤ) : ZMod S.P)

def H (j : ℕ) : characteristic_locus → mem_of_coordinate_extension D (S.residue_specialization_index j) := fun ω c => ((L.level_integer_value j ω c / S.P + L.level_integer_value (j + 1) ω c : ℤ) : ZMod (S.residue_specialization_index j))

def exists_residue_specialization (k : ℕ) : characteristic_locus → mem_of_coordinate_extension D (S.P ^ k) := fun ω => change_residue_modulus (S.P ^ k) (L.indexed_characteristic_locus ω)

end invariant_pair_family

end ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1
