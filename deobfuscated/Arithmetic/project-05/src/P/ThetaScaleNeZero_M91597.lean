import P.MemPrimeMatrixLatticeIff_M39482
import P.MatrixBoundOfSplitMap_M98138

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix in
theorem theta_product_addition_formula {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}
    (h : is_period_matrix Ω) {r : ℕ}
    (hr : r ≠ 0) (a : Fin (2 * r) → matrix_parameter_space n) :
    r ^ Fintype.card n * ∏ i, theta_value_1 Ω (geometric_differential (a i - (r : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : paired_residue_indices n r, complex_phase ((0 : paired_residue_indices n r → ℚ) b + matrix_parameter_pairing (matrix_parameter_of_residues b)
        (∑ j, a j) : ℚ) *
        ∏ i, theta_value_1 Ω (geometric_differential (a i + matrix_parameter_of_residues b)) := by
  have := NeZero.mk hr
  have tendsto_inv_pow_at_top_zero : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let x : Fin (2 * r) → n → ℂ := fun i j => (a i).1 j
  let y : Fin (2 * r) → n → ℂ := fun i j => (a i).2 j
  let G : (Fin (2 * r) → n → ℂ) → ℂ := fun d => complex_phase (∑ i, period_kernel Ω (d i + x i) (y i) (x i))
  let c : (n → ℤ) → n → ℂ := fun l j => l j
  have cs : ∀ L : Fin (2 * r) → n → ℤ, c (∑ i, L i) = ∑ i, c (L i) := fun L => by
    funext j
    simp [c]
  have lhs : HasSum (fun L : Fin (2 * r) → n → ℤ => G fun i => c (L i) - (r : ℂ)⁻¹ • ∑ j, c (L j))
      (∏ i, theta_value_1 Ω (geometric_differential (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    convert theta_product_identity_1 h fun i => a i - (r : ℚ)⁻¹ • ∑ j, a j using 2 with L
    refine congrArg complex_phase ((sum_centered_pairing_eq hr _ _ _).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    congr 1 <;> funext j <;> simp [x, y, c, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    field_simp
    ring
  have rhs : ∀ b : paired_residue_indices n r, HasSum (fun K : Fin (2 * r) → n → ℤ =>
      complex_phase (∑ j, 2 * ((∑ i, K i j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i j => K i j + (b.1 j : ℕ) / r)
      (complex_phase ((0 : paired_residue_indices n r → ℚ) b + matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j,
        a j) : ℚ) * ∏ i, theta_value_1 Ω (geometric_differential (a i + matrix_parameter_of_residues b))) := fun b => by
    refine ((theta_product_identity_1 h fun i => a i + matrix_parameter_of_residues b).mul_left _).congr_fun fun K =>
      ?_
    rw [← complex_phase_add, ← complex_phase_add]
    congr 1
    simp only [period_kernel, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have : ∀ i, ((fun j => (K i j : ℂ) + (b.1 j : ℕ) / r) + x i) =
        (fun j => (K i j : ℂ)) + fun j => (((a i + matrix_parameter_of_residues b).1 j : ℚ) : ℂ) := fun i => by
      funext j
      simp [x, matrix_parameter_of_residues]
      ring
    simp only [this]
    rw [← sub_eq_zero]
    generalize (∑ i : Fin (2 * r), (_ : n → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [dotProduct, Finset.mul_sum,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * r))))]
    simp only [matrix_parameter_pairing, matrix_parameter_of_residues, x, y, dotProduct, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Pi.add_apply,
      Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add]
    push_cast
    suffices e : ∀ A B C D E S T : n → ℂ, (∀ j, A j + B j - C j = S j - T j + D j - E j) →
      ∑ j, A j + (q + ∑ j, B j - ∑ j, C j) - (∑ j, S j - ∑ j, T j + (q + ∑ j, D j - ∑ j,
        E j)) = 0 from
      e _ _ _ _ _ _ _ fun j => by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
    intro A B C D E S T e
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    linear_combination this
  let w : (Fin (2 * r) → n → ℤ) → n → Fin r := fun L j =>
    ⟨((-∑ i, L i j) % r).toNat, by
      have := Int.emod_lt_of_pos (-∑ i, L i j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-∑ i, L i j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  let J : (Fin (2 * r) → n → ℤ) → (n → Fin r) × (Fin (2 * r) → n → ℤ) := fun L =>
    (w L, fun i j => L i j + (-∑ i, L i j) / r)
  have h_loc_13420 : ∀ L j, ∑ i, (J L).2 i j + (J L).1 j = r * ((-∑ i, L i j) / r) := fun L j => by
    simp only [J, hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination Int.emod_add_mul_ediv (-∑ i, L i j) r
  have inj : Function.Injective J := fun L L' e => funext₂ fun i j => by
    have a := h_loc_13420 L j
    rw [e, h_loc_13420, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
    have := congrFun₂ (congrArg Prod.snd e) i j
    simp only [J] at this
    omega
  let F : (n → Fin r) × (Fin (2 * r) → n → ℤ) → ℂ := fun t => ∑ b : n → Fin r,
    complex_phase (∑ j, 2 * ((∑ i, t.2 i j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i j => t.2 i j + (t.1 j : ℕ) / r
  have tot : HasSum F (r ^ Fintype.card n * ∏ i, theta_value_1 Ω (geometric_differential (a i - (r : ℚ)⁻¹ • ∑ j,
    a j))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, finite_character_orthogonality hr]
      rw [ite_eq_right fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -∑ i, (t.2 i j - u j) = t.1 j + r * u j := fun j => by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i j => t.2 i j - u j, Prod.ext (funext fun j =>
        Fin.ext (Nat.cast_injective (R := ℤ) ?_))
        (funext₂ fun i j => ?_)⟩
      · refine (hw (fun i j => t.2 i j - u j) j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · simp only [J]
        rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add, sub_add_cancel]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, finite_character_orthogonality hr]
      rw [ite_eq_left fun j => ⟨_, h_loc_13420 L j⟩]
      congr 2
      funext i j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-∑ i, L i j) r)
      rw [← hw] at this
      simp only [J, c, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

end ExplicitBounds_1.ArithmeticLinearAlgebra

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : padic_galois_group} [NumberField M] {E : ℚ → rational_alg_closure} {θ : matrix_parameter_space n →
    rational_alg_closure} {Φ : number_field_extension_data_1 M →* AddMonoid.End (matrix_parameter_space n ⧸ prime_matrix_lattice n)}
  {e₀ : rational_alg_closure →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem theta_scale_ne_zero (m : ComplexThetaRealization e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_lattice_shift_theta_ne_zero m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.exists_rational_intertwiner_of_weight_vanishing] at hb
  exact left_ne_zero_of_mul hb

theorem theta_product_sum_identity (m : ComplexThetaRealization e₀ Ω c E θ) (a : Fin 4 → matrix_parameter_space n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : paired_residue_indices n 2, E (matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j, a j)) * ∏ i,
        θ (a i + matrix_parameter_of_residues b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := theta_product_addition_formula m.sg two_ne_zero a
  simp only [m.exists_rational_intertwiner_of_weight_vanishing, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (theta_scale_ne_zero m)) this

end ExplicitBounds_1.ArithmeticLinearAlgebra

end
