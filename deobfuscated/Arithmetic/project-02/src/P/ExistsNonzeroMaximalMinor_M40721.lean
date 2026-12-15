import P.ThetaPeriodValueNeZero_M94179

namespace NumberFieldEmbeddings_1

open Matrix

theorem exists_nonzero_maximal_minor {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq β]
    {A : Matrix α β K} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ I : β → α, (A.submatrix I id).det ≠ 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (hn I)

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def derivation_coordinate_condition (Λ : AddSubgroup (period_coordinate_space ν)) (b : period_coordinate_space ν) : Prop :=
  ∀ l ∈ Λ, ∃ n : ℤ, real_pairing b l = n

theorem exists_lattice_vector_of_integral_pairing {x : period_coordinate_space ν} (h : ∀ l, ∃ n : ℤ,
    real_pairing (period_lattice_vector l) x = n) : ∃ l, x = period_lattice_vector l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [real_pairing, period_lattice_vector, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn
      (0, Pi.single i 1)
  · simpa [real_pairing, period_lattice_vector, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem mem_lattice_of_integral_pairings {Λ : AddSubgroup (period_coordinate_space ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = period_lattice_vector l) {x : period_coordinate_space ν}
    (h : ∀ b, derivation_coordinate_condition Λ b → ∃ n : ℤ, real_pairing b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ :=
    exists_lattice_vector_of_integral_pairing fun l => h _ fun y hy => (hΛ y hy).elim fun l' e =>
    ⟨_, e ▸ real_pairing_period_vectors l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' period_lattice_vector period_lattice_vector_add)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) :
    (∃ n : ℤ, real_pairing (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (period_lattice_vector l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i,
      l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1,
      0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [real_pairing, period_lattice_vector, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem residue_coordinates_derivation_condition {Λ : AddSubgroup (period_coordinate_space ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = period_lattice_vector l) (b : paired_residue_indices ν 2) :
    derivation_coordinate_condition Λ ((16 : ℝ) • residue_period_coordinates b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [residue_vector_eq_inv_smul_period, smul_smul, real_pairing_smul_left_1,
    real_pairing_period_vectors]
  generalize (integer_series_to_laurent b).1 ⬝ᵥ l.2 - (integer_series_to_laurent b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem derivation_coordinate_condition.add {Λ : AddSubgroup (period_coordinate_space ν)} {b b' : period_coordinate_space ν} (h : derivation_coordinate_condition Λ b)
    (h' : derivation_coordinate_condition Λ b') : derivation_coordinate_condition Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [real_pairing_add_left, e, e', Int.cast_add]⟩

theorem automorphic_value_proportionality {Ω : Matrix ν ν ℂ} (h : is_period_matrix Ω) {Λ : AddSubgroup (period_coordinate_space ν)}
    (hΛ : ∀ y ∈ Λ, ∃ l, y = period_lattice_vector l)
    {a a' : period_coordinate_space ν} {c : ℂ} (k : ∀ t, derivation_coordinate_condition Λ ((16 : ℝ) • t) →
      stable_of_integral_pairing 1 t (theta_value_1 Ω) ((16 : ℝ) • a) = c * stable_of_integral_pairing 1 t (theta_value_1 Ω)
        ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : period_coordinate_space ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.exists_period_of_theta_proportional (a := (8 : ℝ) • a) (a' :=
    (8 : ℝ) • a') (c := c)
    (funext fun b => by
      simpa only [theta_period_value, e, Pi.smul_apply,
        smul_eq_mul] using k _ (residue_coordinates_derivation_condition hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + period_lattice_vector ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, period_lattice_vector_zsmul]
    norm_num
  have key (t) (ht : derivation_coordinate_condition Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      complex_phase (-(real_pairing (period_lattice_vector ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * complex_phase
        ((2 * real_pairing t (period_lattice_vector ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.theta_period_value_ne_zero even_two two_ne_zero
      ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + residue_period_coordinates b) (smul_add (16 : ℝ) t _ ▸ ht.add
      (residue_coordinates_derivation_condition hΛ b))
    have h₂ : stable_of_integral_pairing 1 (t + residue_period_coordinates b) (theta_value_1 Ω) ((16 : ℝ) • a') ≠ 0 :=
      mul_ne_zero (complex_phase_ne_zero _) fun z => hb (by
      simp [theta_period_value, stable_of_integral_pairing, smul_smul, add_assoc, z])
    rw [e', theta_translate_lattice_shift h, mul_left_inj' h₂] at h₁
    rw [← h₁, real_pairing_add_left, residue_vector_eq_inv_smul_period,
      real_pairing_smul_left_1 _ _ (_⁻¹), period_lattice_vector_zsmul,
      real_pairing_smul_right_2 (period_lattice_vector _), real_pairing_period_vectors]
    generalize (integer_series_to_laurent b).1 ⬝ᵥ l.2 - (integer_series_to_laurent b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (complex_phase_eq_of_even_shift_1 n ?_).symm
    push_cast
    ring
  refine mem_lattice_of_integral_pairings hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [real_pairing]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (complex_phase_ne_zero _))] at h₁
  obtain ⟨n, hn⟩ := integer_of_phase_two_mul_eq_one (h₁.trans (by simp [real_pairing, complex_phase]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, real_pairing_smul_left_1, real_pairing_smul_right_2,
    inv_mul_cancel_left₀ (by norm_num)]

end NumberFieldEmbeddings_1

end
