import P.IntegralConditionOfDvd_M39478
import P.ExistsUpperTriangularFactor_M49154

namespace NumberFieldEmbeddings_1

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def invariant_matrix_subring (α : G →* RingAut (integral_matrix_subring j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (integral_matrix_subring j).subtype

private theorem mem_fixed_matrix_ring_iff {α : G →* RingAut (integral_matrix_subring j)} {a : Matrix κ κ ℤ} :
    a ∈ invariant_matrix_subring α ↔ ∃ h : a ∈ integral_matrix_subring j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [invariant_matrix_subring, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem exists_integral_trace_denominator [Fintype G] (α : G →* RingAut (integral_matrix_subring j)) {d : ℕ} (dual : complex_structure_condition j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) (φ : invariant_matrix_subring α →+ ℤ) :
    ∃ b : invariant_matrix_subring α, ∀ a : invariant_matrix_subring α, (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : integral_matrix_subring j) : ((∑ s, α s a : integral_matrix_subring j) : Matrix κ κ ℤ) ∈ invariant_matrix_subring α :=
    mem_fixed_matrix_ring_iff.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : integral_matrix_subring j →+ invariant_matrix_subring α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := mem_fixed_matrix_ring_iff.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) : ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one, map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : integral_matrix_subring j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

def modular_matrix_size (t : ℕ) : ℕ := order_bound_mul_parameter (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

theorem computable_modular_matrix : Computable modular_matrix_size :=
  computable_finite_matrix.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem equivariant_integer_matrix_bound : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ arithmetic_scheme_data) (χ : G →* arithmetic_scheme_data) (E E' : Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t → complex_structure_condition j t.factorial → IsPolarizationOfExponent j E t.factorial → IsPolarizationOfExponent j E' t.factorial →
    (∀ s, integral_matrix_pair_condition (ρ s) (χ s) E E) → (∀ s, integral_matrix_pair_condition (ρ s) (χ s) E' E') →
    (∀ s a, matrix_correspondence j j a → ∃ a', matrix_correspondence j j a' ∧ mat_104 (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ matrix_correspondence j j u ∧ (∀ s, mat_104 (ρ s) (ρ s) u u) ∧
      (jᵀ * (modular_matrix_size t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual cont_diff_and_polynomial_of_linear_generators is_term_of_polynomial conj conj' lin
  obtain ⟨α, hα⟩ := exists_action_by_matrix_conjugation lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (arithmetic_scheme_data.galois_prime_set_estimate (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : arithmetic_scheme_data) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, integral_matrix_pair_condition (ρ s) (χ s) F F) (s) (a b : integral_matrix_subring j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E := arithmetic_scheme_data.map_injective_1 (by
    rw [map_int_matrix_mul, map_int_matrix_mul, transpose_map, hα, hα, integral_pair_iff_matrix_action.1 (hF s),
      integral_pair_iff_matrix_action.1 (conj s), ← matrix_action_mul_right, ← matrix_action_transpose_mul, ← transpose_map,
      ← map_int_matrix_mul, ← map_int_matrix_mul, e])
  let π : arithmetic_scheme_data →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    cont_diff_and_polynomial_of_linear_generators.polarized_automorphism_preserves_adjoint t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t := (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (graded_generator_bound : IsPolarizationOfExponent j F t.factorial) (hF : ∀ s, integral_matrix_pair_condition (ρ s) (χ s) F F) :
      ∀ a ∈ invariant_matrix_subring β, ∀ b, F * b = aᵀ * E → b ∈ invariant_matrix_subring β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := mem_fixed_matrix_ring_iff.1 ha
    refine mem_fixed_matrix_ring_iff.2 ⟨graded_generator_bound.polarization_adjoint_integral cont_diff_and_polynomial_of_linear_generators ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, graded_generator_bound.polarization_adjoint_integral cont_diff_and_polynomial_of_linear_generators ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := graded_generator_bound.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y => nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := polarization_comparison_1 κ j (invariant_matrix_subring β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (mem_fixed_matrix_ring_iff.1 ha).1)
    (cont_diff_and_polynomial_of_linear_generators.integral_condition_of_dvd d) (is_term_of_polynomial.integral_condition_of_dvd d) (closed cont_diff_and_polynomial_of_linear_generators conj) (closed is_term_of_polynomial conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (exists_integral_trace_denominator β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a => (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := mem_fixed_matrix_ring_iff.1 hu
  refine ⟨u, unit, matrix_correspondence_self.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [mat_104]
  conv_rhs => rw [show u.map ((↑) : ℤ → arithmetic_scheme_data) = _ from this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end NumberFieldEmbeddings_1
