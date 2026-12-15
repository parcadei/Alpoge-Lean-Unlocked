module
public import P.IntegralCoordinateLiftRelation_M04957
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis

variable {O : Type} [CommRing O] [IsDomain O] {D : Type} [Fintype D] [DecidableEq D]
  {m0 M v₁ v' add_le_pow_add_succ q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero add_le_pow_add_succ] [NeZero q]

private theorem div_lt_of_mul_bound (a : ℕ) (ha : a < m0 * M * v₁ * v') : a / (m0 * M) < v₁ * v' := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos m0) (NeZero.pos M))]
  calc a < m0 * M * v₁ * v' := ha
    _ = v₁ * v' * (m0 * M) := by ring

private theorem mixed_radix_digits_eq_iff (a b : ℕ) (ha : a < m0 * M * v₁ * v') (hb : b < m0 * M * v₁ * v') :
    (a % (m0 * M * v₁) / (m0 * M) = b % (m0 * M * v₁) / (m0 * M) ∧
      ((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')) ↔
      ((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v')) := by
  have h1 : 0 < v₁ := NeZero.pos v₁
  have hA := div_lt_of_mul_bound a ha
  have hB := div_lt_of_mul_bound b hb
  have hA' : a / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc a / (m0 * M) < v₁ * v' := hA
      _ = v' * v₁ := mul_comm _ _
  have hB' : b / (m0 * M) / v₁ < v' := by
    rw [Nat.div_lt_iff_lt_mul h1]
    calc b / (m0 * M) < v₁ * v' := hB
      _ = v' * v₁ := mul_comm _ _
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul a (m0 * M) v₁,
    ← Nat.div_div_eq_div_mul b (m0 * M) v₁, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hA', Nat.mod_eq_of_lt hB', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  constructor
  · rintro ⟨hm, hd⟩
    rw [← Nat.mod_add_div (a / (m0 * M)) v₁, ← Nat.mod_add_div (b / (m0 * M)) v₁, hm, hd]
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

private theorem lift_eq_iff_split_fst (x y : mem_of_coordinate_extension D (m0 * M * v₁ * v')) :
    (optional_coordinate_row (m0 * M) (reduce_coordinates (m0 * M * v₁) x) = optional_coordinate_row (m0 * M) (reduce_coordinates (m0 * M * v₁) y) ∧
      integral_coordinate_lift_1 (m0 * M * v₁) v' x = integral_coordinate_lift_1 (m0 * M * v₁) v' y) ↔
      (split_witt_coordinates m0 M (v₁ * v') x).1 = (split_witt_coordinates m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [optional_coordinate_row, reduce_coordinates, integral_coordinate_lift_1, split_witt_coordinates, ZMod.val_natCast]
  exact mixed_radix_digits_eq_iff (x j).val (y j).val (ZMod.val_lt _) (ZMod.val_lt _)

private theorem reduction_eq_iff_split_fst (x y : mem_of_coordinate_extension D (m0 * M * v₁ * v')) :
    optional_coordinate_row (m0 * M) x = optional_coordinate_row (m0 * M) y ↔ (split_witt_coordinates m0 M (v₁ * v') x).1 = (split_witt_coordinates m0 M (v₁ * v') y).1 := by
  simp only [funext_iff, optional_coordinate_row, split_witt_coordinates]
  refine forall_congr' fun j => ?_
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (div_lt_of_mul_bound _ (ZMod.val_lt (x j))),
    Nat.mod_eq_of_lt (div_lt_of_mul_bound _ (ZMod.val_lt (y j)))]

private theorem reduce_coordinates_cast (x : mem_of_coordinate_extension D (m0 * M * v₁ * v')) (j : D) :
    (((reduce_coordinates (m0 * M * v₁) x j).val : ℕ) : ZMod m0) = (((x j).val : ℕ) : ZMod m0) := by
  simp only [reduce_coordinates, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ ⟨M * v₁, by ring⟩]

private theorem coordinate_cast_eq_of_span_mem (c : Module.Basis D ℤ O) {q : ℕ} (z w : mem_of_coordinate_extension D q)
    (h : exists_uniform_adjoint_residual_bound c z - exists_uniform_adjoint_residual_bound c w ∈ Ideal.span {(m0 : O)}) (j : D) :
    (((z j).val : ℕ) : ZMod m0) = (((w j).val : ℕ) : ZMod m0) := by
  rw [← coordinates_mod_eq_zero_iff c m0] at h
  have hj := congrFun h j
  simp only [basis_coordinates_mod, map_sub, Finsupp.coe_sub, Pi.sub_apply, repr_lift_apply, Int.cast_sub, Int.cast_natCast,
    Pi.zero_apply, sub_eq_zero] at hj
  exact hj

private theorem mul_mem_ideal_mul_span_iff {I : Ideal O} {c t : O} (hc : c ≠ 0) :
    c * t ∈ I * Ideal.span {c} ↔ t ∈ I := by
  rw [Ideal.mem_mul_span_singleton]
  constructor
  · rintro ⟨z, hz, bounded_integral_weighted_coeff⟩
    have hzt : z = t := mul_right_cancel₀ hc (by rw [bounded_integral_weighted_coeff, mul_comm])
    exact hzt ▸ hz
  · intro ht
    exact ⟨t, ht, mul_comm _ _⟩

private theorem basis_coordinates_mod_sub (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) :
    basis_coordinates_mod b q (s - t) = basis_coordinates_mod b q s - basis_coordinates_mod b q t := by
  simpa only [coordinates_eq_basis_mod] using map_sub (coordinate_extension_add_hom b q) s t

private theorem coordinate_sum_equivariant (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {q : ℕ}
    (x : mem_of_coordinate_extension D q) : exists_uniform_adjoint_residual_bound b' x = σ (exists_uniform_adjoint_residual_bound b x) := by
  simp only [exists_uniform_adjoint_residual_bound, map_sum, map_zsmul, hb']

private theorem nat_mul_mem_span_mul_iff [CharZero O] {N₀ : ℕ} (t : O) :
    (m0 : O) * t ∈ Ideal.span {((m0 * N₀ : ℕ) : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, Nat.cast_mul,
    mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 (NeZero.ne m0))]

private theorem span_nat_cast_mul_le {N₀ : ℕ} :
    Ideal.span {((m0 * N₀ : ℕ) : O)} ≤ Ideal.span {(m0 : O)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨N₀, by push_cast; ring⟩

private theorem automorphism_mem_span_nat_iff (σ : O ≃+* O) (N₀ : ℕ) (t : O) :
    σ t ∈ Ideal.span {(N₀ : O)} ↔ t ∈ Ideal.span {(N₀ : O)} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨σ.symm c, σ.injective ?_⟩
    rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, by rw [map_mul, map_natCast]⟩

def split_ideal_coordinates (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M add_le_pow_add_succ v' : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) :
    (O ⧸ 𝔫) × (D → ℕ) × (D → ZMod v') :=
  (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b (reduce_coordinates add_le_pow_add_succ x)), optional_coordinate_row (m0 * M) (reduce_coordinates add_le_pow_add_succ x), integral_coordinate_lift_1 add_le_pow_add_succ v' x)

def ideal_residue_coordinates (b' : Module.Basis D ℤ O) (𝔫 : Ideal O) (m0 M : ℕ) {q : ℕ} (x : mem_of_coordinate_extension D q) :
    (O ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (exists_uniform_adjoint_residual_bound b' x), optional_coordinate_row (m0 * M) x)

section Map
variable {K : Type} [Field K]

theorem residue_kernel_of_prime_product (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') (b : Module.Basis D ℤ O) (ι : O →+* K) (hι : ι (m0 : O) ≠ 0) {𝔫 : Ideal O}
    (h_loc_14661 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (split_ideal_coordinates b 𝔫 m0 M add_le_pow_add_succ v') =
      Setoid.ker (fun x : mem_of_coordinate_extension D q => (ι (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x)), split_witt_coordinates m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_loc_14661
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have key : ∀ x y : mem_of_coordinate_extension D (m0 * M * v₁ * v'), split_witt_coordinates m0 M (v₁ * v') x = split_witt_coordinates m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (exists_uniform_adjoint_residual_bound b (reduce_coordinates (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (exists_uniform_adjoint_residual_bound b (reduce_coordinates (m0 * M * v₁) y)) ↔
        ι (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x)) = ι (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, modular_lift_decomposition_1 (add_le_pow_add_succ := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, modular_lift_decomposition_1 (add_le_pow_add_succ := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, mul_mem_ideal_mul_span_iff hm, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [split_ideal_coordinates, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : split_witt_coordinates m0 M (v₁ * v') x = split_witt_coordinates m0 M (v₁ * v') y := by
      refine Prod.ext ((lift_eq_iff_split_fst x y).1 hct) (funext fun j => ?_)
      have hj := coordinate_cast_eq_of_span_mem b _ _ (hle (Ideal.Quotient.eq.1 hc)) j
      rw [reduce_coordinates_cast, reduce_coordinates_cast] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (lift_eq_iff_split_fst x y).2 (congrArg Prod.fst hr)⟩

theorem frobenius_residue_kernel_comparison (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) (ι : O →+* K)
    (hι : ι (m0 : O) ≠ 0) {P : ℕ} (hσ : ∀ a, ι (σ a) = ι a ^ P) {𝔫 : Ideal O}
    (h_loc_14661 : 𝔫 = RingHom.ker ι * Ideal.span {(m0 : O)}) :
    Setoid.ker (ideal_residue_coordinates b' 𝔫 m0 M) =
      Setoid.ker (fun x : mem_of_coordinate_extension D q => (ι (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x)), split_witt_coordinates m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_loc_14661
  have hm : (m0 : O) ≠ 0 := fun h => hι (by rw [h, map_zero])
  have hle : RingHom.ker ι * Ideal.span {(m0 : O)} ≤ Ideal.span {(m0 : O)} := Ideal.mul_le_right
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hσ 0
    simp at h0
  have key : ∀ x y : mem_of_coordinate_extension D (m0 * M * v₁ * v'), split_witt_coordinates m0 M (v₁ * v') x = split_witt_coordinates m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (exists_uniform_adjoint_residual_bound b' x) =
        Ideal.Quotient.mk (RingHom.ker ι * Ideal.span {(m0 : O)}) (exists_uniform_adjoint_residual_bound b' y) ↔
        ι (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x)) = ι (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, coordinate_sum_equivariant b b' σ hb' x, coordinate_sum_equivariant b b' σ hb' y, ← map_sub, residue_lift_decomposition (add_le_pow_add_succ := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      residue_lift_decomposition (add_le_pow_add_succ := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast,
      mul_mem_ideal_mul_span_iff hm, RingHom.mem_ker, hσ, pow_eq_zero_iff hP, map_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [ideal_residue_coordinates, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : split_witt_coordinates m0 M (v₁ * v') x = split_witt_coordinates m0 M (v₁ * v') y :=
      Prod.ext ((reduction_eq_iff_split_fst x y).1 hcell)
        (funext fun j => coordinate_cast_eq_of_span_mem b' x y (hle (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (reduction_eq_iff_split_fst x y).2 (congrArg Prod.fst hr)⟩

end Map

section Principal
variable [CharZero O]

theorem residue_kernel_of_principal_ideal (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') (b : Module.Basis D ℤ O) {N₀ : ℕ} (hN : N₀ ∣ M) {𝔫 : Ideal O}
    (h_loc_14661 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (split_ideal_coordinates b 𝔫 m0 M add_le_pow_add_succ v') =
      Setoid.ker (fun x : mem_of_coordinate_extension D q => (basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x)), split_witt_coordinates m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_loc_14661
  have key : ∀ x y : mem_of_coordinate_extension D (m0 * M * v₁ * v'), split_witt_coordinates m0 M (v₁ * v') x = split_witt_coordinates m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (exists_uniform_adjoint_residual_bound b (reduce_coordinates (m0 * M * v₁) x)) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (exists_uniform_adjoint_residual_bound b (reduce_coordinates (m0 * M * v₁) y)) ↔
        basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x)) = basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, modular_lift_decomposition_1 (add_le_pow_add_succ := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x, modular_lift_decomposition_1 (add_le_pow_add_succ := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub,
      ← mul_sub, nat_mul_mem_span_mul_iff, ← coordinates_mod_eq_zero_iff b N₀, basis_coordinates_mod_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [split_ideal_coordinates, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hct⟩
    have hr : split_witt_coordinates m0 M (v₁ * v') x = split_witt_coordinates m0 M (v₁ * v') y := by
      refine Prod.ext ((lift_eq_iff_split_fst x y).1 hct) (funext fun j => ?_)
      have hj := coordinate_cast_eq_of_span_mem b _ _ (span_nat_cast_mul_le (Ideal.Quotient.eq.1 hc)) j
      rw [reduce_coordinates_cast, reduce_coordinates_cast] at hj
      exact hj
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (lift_eq_iff_split_fst x y).2 (congrArg Prod.fst hr)⟩

theorem principal_residue_kernel_eq (hA : add_le_pow_add_succ = m0 * M * v₁) (hq : q = add_le_pow_add_succ * v') (b b' : Module.Basis D ℤ O) (σ : O ≃+* O) (hb' : ∀ j, b' j = σ (b j)) {N₀ : ℕ}
    (hN : N₀ ∣ M) {𝔫 : Ideal O} (h_loc_14661 : 𝔫 = Ideal.span {((m0 * N₀ : ℕ) : O)}) :
    Setoid.ker (ideal_residue_coordinates b' 𝔫 m0 M) =
      Setoid.ker (fun x : mem_of_coordinate_extension D q => (basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x)), split_witt_coordinates m0 M (v₁ * v') x)) := by
  subst hA
  subst hq
  subst h_loc_14661
  have key : ∀ x y : mem_of_coordinate_extension D (m0 * M * v₁ * v'), split_witt_coordinates m0 M (v₁ * v') x = split_witt_coordinates m0 M (v₁ * v') y →
      (Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (exists_uniform_adjoint_residual_bound b' x) =
        Ideal.Quotient.mk (Ideal.span {((m0 * N₀ : ℕ) : O)}) (exists_uniform_adjoint_residual_bound b' y) ↔
        basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M x)) = basis_coordinates_mod b N₀ (exists_uniform_adjoint_residual_bound b (change_coordinate_modulus m0 M y))) := by
    intro x y hr
    rw [Ideal.Quotient.eq, coordinate_sum_equivariant b b' σ hb' x, coordinate_sum_equivariant b b' σ hb' y, ← map_sub, residue_lift_decomposition (add_le_pow_add_succ := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b x,
      residue_lift_decomposition (add_le_pow_add_succ := m0 * M * v₁) (q := m0 * M * v₁ * v') rfl rfl b y, hr, add_sub_add_right_eq_sub, ← mul_sub, map_mul, map_natCast, nat_mul_mem_span_mul_iff,
      automorphism_mem_span_nat_iff, ← coordinates_mod_eq_zero_iff b N₀, basis_coordinates_mod_sub, sub_eq_zero]
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  simp only [ideal_residue_coordinates, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hcell⟩
    have hr : split_witt_coordinates m0 M (v₁ * v') x = split_witt_coordinates m0 M (v₁ * v') y :=
      Prod.ext ((reduction_eq_iff_split_fst x y).1 hcell)
        (funext fun j => coordinate_cast_eq_of_span_mem b' x y (span_nat_cast_mul_le (Ideal.Quotient.eq.1 hc)) j)
    exact ⟨(key x y hr).1 hc, hr⟩
  · rintro ⟨hi, hr⟩
    exact ⟨(key x y hr).2 hi, (reduction_eq_iff_split_fst x y).2 (congrArg Prod.fst hr)⟩

end Principal

end com_125.Field
