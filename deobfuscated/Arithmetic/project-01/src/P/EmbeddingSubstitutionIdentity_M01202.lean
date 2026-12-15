import P.Core_M06462

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Module

noncomputable section
namespace finite_place_sum.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : auxiliary_index_type n → k}
open is_dependent_over_set.MonomialExpansion

theorem theta_quartic_substitution (h : EvenThetaCharacter 2 E θ) (a : auxiliary_index_type n) {l} (hl : l ∈ NondegenerateAdjointRepresentation n) :
    exists_homogeneous_polynomial_over_algebra 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + auxiliary_polynomial_substitution_1 a l)) • exists_homogeneous_polynomial_over_algebra 4 E θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * witt_pullback _ (exists_coordinate_slice_degree_lt_three b) l = z := by
    obtain ⟨w, rfl⟩ := mem_lattice_iff_int_pair.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, coordinate_slice_eq_pair_index four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← auxiliary_substitution_eq_2, auxiliary_polynomial_substitution_1, polynomial_index_of_pair, dotProduct]⟩
  rw [Pi.smul_apply, exists_homogeneous_polynomial_over_algebra, exists_homogeneous_polynomial_over_algebra, smul_add, add_right_comm, h.eve_101 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)), ← character_double_eq_one h z, ← h.add,
    ← hz]
  congr 2
  simp only [auxiliary_substitution_eq_2, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem den (a : auxiliary_index_type n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ NondegenerateAdjointRepresentation n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _), PolynomialSystems.pow_mul_mem_of_span_mul_le.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end finite_place_sum.K

namespace finite_place_sum.ControlledFiberMap

variable {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}

theorem embedding_substitution_identity {n : Type} [Fintype n] [DecidableEq n] {L : Equ_100} [NumberField L] (Y : Ab L e ε n) {τ : compatible_group_actions L}
    (f : group_condition_of_coprime Y.Φ τ (2 * 4 ^ 2)) {a a' : auxiliary_index_type n} (u : Y.Φ τ a = a') :
    ∃ c : Alg_100, ∀ b, τ.1 (is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε Y.θ a b) = c * is_dependent_over_set.exists_homogeneous_polynomial_over_algebra 4 ε Y.θ a' b := by
  have h := Y.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, finite_index_system_data, u₃⟩ := subspace_action_sub_mem Y.measure_estimate_of_continuous_graph τ (N := 2 * 4 ^ 2 * m) (by positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ NondegenerateAdjointRepresentation n := adjoint_mem_of_dvd (dvd_mul_left _ _) hm
  have w := K.theta_quartic_substitution h a' (QuotientAddGroup.eq_iff_sub_mem.1 ((finite_index_system_data a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := MonomialExpansion.smul_coordinate_mem four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_adjoint_correction h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation n := adjoint_mem_of_dvd ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ NondegenerateAdjointRepresentation n := smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, is_dependent_over_set.exists_homogeneous_polynomial_over_algebra, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.eve_101 _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (ε (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) _)), ← y₃, ← h.add]
  congr 2
  simp only [MonomialExpansion.auxiliary_substitution_eq_2, map_add, LinearMap.add_apply]
  linear_combination MonomialExpansion.witt_pairing_skew y (4 • U a)

end finite_place_sum.ControlledFiberMap
