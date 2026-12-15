import P.MatrixBoundOfSplitMap_M98138
import P.DifferentiablePointGermMul_M69865
import P.PresentationSupportRestriction_M39119

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : period_coordinate_space (Fin h)}

theorem period_translate_product (hW : is_period_matrix W) (r₀ : r ≠ 0) :
    ∃ c : paired_residue_indices (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → period_coordinate_space (Fin h)) B δ, ∑ j, A j = r • B → ∑ j,
      β j = r • δ →
      (r : ℂ) ^ h * ∏ j, stable_of_integral_pairing 1 (β j) (theta_value_1 W) (A j) =
        ∑ b, complex_phase (c b) * complex_phase ((-r : ℤ) * real_pairing (residue_period_coordinates b) δ) * ∏ j,
          stable_of_integral_pairing 1 (β j - δ + residue_period_coordinates b) (theta_value_1 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (even_theta_relations hW r₀).exists_shift_norm_prod_ge
  have dense : DenseRange (geometric_differential : matrix_parameter_space (Fin h) → period_coordinate_space (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ =>
      Rat.denseRange_cast)
  have cont := hW.period_matrix_level_one.continuous_of_power_perturbation_bound
  have real (a : Fin (2 * r) → period_coordinate_space (Fin h)) :
    (r : ℂ) ^ h * ∏ i, theta_value_1 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, complex_phase (c b + real_pairing (residue_period_coordinates b) (∑ j, a j)) * ∏ i,
        theta_value_1 W (a i + residue_period_coordinates b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold complex_phase real_pairing
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (geometric_differential : matrix_parameter_space (Fin h) → period_coordinate_space (Fin h)) reindex_add
    have sum : geometric_differential (∑ j, a j) = ∑ j, geometric_differential (a j) := map_sum ρ _ _
    have sub (u v) : geometric_differential (u - v) = geometric_differential u - geometric_differential v := map_sub ρ u v
    have form (u v : matrix_parameter_space (Fin h)) :
      ((matrix_parameter_pairing u v : ℚ) : ℂ) = real_pairing (geometric_differential u) (geometric_differential v) := by
        rw [pairing_geometric_differential, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, reindex_smul_1, sum, reindex_add, differential_of_residues,
      Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ blo_104 A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq blo_104).symm
  have s₁ (A : J → period_coordinate_space (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, blo_104]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => theta_value_1 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j =>
    theta_value_1 W (A j - B + (β j - δ) + residue_period_coordinates (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [stable_of_integral_pairing, Finset.prod_mul_distrib, ← complex_phase_sum_2, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← complex_phase_add, ← complex_phase_add, ← complex_phase_add]
  congr 2
  let σ := LinearMap.mk₂ ℝ (real_pairing : period_coordinate_space (Fin h) → _) real_pairing_add_left
    (fun t a b => real_pairing_smul_left_1 a b t) real_pairing_add_right_1
    fun t a b => real_pairing_smul_right_2 a b t
  have : ∑ j, σ (β j) (A j) + σ (residue_period_coordinates b) ((r : ℝ) • -(B + δ)) = -r * σ
    (residue_period_coordinates b) δ + ∑ j, σ (β j - δ + residue_period_coordinates b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul,
        map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, blo_104]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def period_torsion_hom (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ period_coordinate_space (Fin h) :=
  .mk' (torsion_card_le_degree_pow k) fun a b => by rw [torsion_card_le_degree_pow, period_lattice_vector_add, smul_add, torsion_card_le_degree_pow, torsion_card_le_degree_pow]

theorem torsion_value_scale_cancel (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) :
    torsion_card_le_degree_pow (r * k) (k • l) = torsion_card_le_degree_pow r l := by
  rw [torsion_card_le_degree_pow, ← natCast_zsmul, period_lattice_vector_zsmul, smul_smul, Nat.cast_mul, mul_inv,
    Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), torsion_card_le_degree_pow]

theorem period_lattice_term_neg (l) : period_lattice_term W κ k (-z) l = period_lattice_term W κ k z (-l) := by
  rw [period_lattice_term, period_lattice_term, show torsion_card_le_degree_pow k (-l) = -torsion_card_le_degree_pow k l from map_neg
    (period_torsion_hom h k) l, stable_of_integral_pairing, stable_of_integral_pairing,
    ← theta_value_neg, neg_add, neg_neg, real_pairing_skew_2, real_pairing_neg_left,
      real_pairing_neg_left, neg_neg, real_pairing_skew_2]

namespace period_subring_compatibility

theorem exists_right_inverse_of_independent_rows (b : period_subring_compatibility r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * period_lattice_term W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ :=
    b.exists_commuting_lattice_unit (x := torsion_card_le_degree_pow (r * k) l) (admissible_period_inv_smul (period_lattice_vector_condition l)
    (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [period_lattice_term, show torsion_card_le_degree_pow _ (l + k • p) = torsion_card_le_degree_pow _ l + torsion_card_le_degree_pow _ (k • p) from map_add
    (period_torsion_hom h _) _ _,
    torsion_value_scale_cancel k₀, stable_of_integral_pairing, real_pairing_zero_right, zero_add]
  simpa [complex_phase_zero] using e

theorem weighted_matrix_balance_identity (b : period_subring_compatibility r W κ R) (hW : is_period_matrix W) (r₀ : r ≠ 0)
    (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → period_coordinate_space (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i,
      m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : paired_residue_indices (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, period_lattice_term W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i,
          period_lattice_term W κ (r * k) (A i - B) (l i - d + k • integer_series_to_laurent c) ^ m i := by
  obtain ⟨c, hc⟩ := period_translate_product hW r₀
  let t := period_torsion_hom h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : paired_residue_indices (Fin h) r) (i) :
    torsion_card_le_degree_pow (r * k) (l i - d + k • integer_series_to_laurent c) = t (l i) - t d + residue_period_coordinates c := by
    rw [residue_vector_eq_inv_smul_period, ← map_sub, ← torsion_card_le_degree_pow,
      ← show t (k • integer_series_to_laurent c) = _ from torsion_value_scale_cancel k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a =>
    mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.phase_pairing_mem
      (residue_coordinates_admissible a)
    (admissible_period_inv_smul (period_lattice_vector_condition d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [period_lattice_term, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i,
    κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end period_subring_compatibility

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : period_coordinate_space (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem projective_polynomial_condition.div_mem_of_projective_polynomial_condition (h : projective_polynomial_condition R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem projective_polynomial_condition.congr (h : projective_polynomial_condition R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R)
    (h₂ : ν' / ν ∈ R) : projective_polynomial_condition R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem sum_div_mem_of_div_mem [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace period_subring_compatibility

theorem period_term_projective_condition_1 (b : period_subring_compatibility r W κ R) (r₀ : r ≠ 0) :
    projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.exists_right_inverse_of_independent_rows r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by
    simpa using b.period_lattice_membership (pow_ne_zero 2 r₀)
      (period_lattice_vector_zero ▸ period_lattice_vector_condition 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem period_term_add_sub_identity (b : period_subring_compatibility r W κ R) (hW : is_period_matrix W) (hr : 2 ≤ r)
    (hx : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) x) ν) (hz : ∀ l,
      period_lattice_term W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    period_lattice_term W κ (r ^ 2) (x + z) l * period_lattice_term W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.period_term_projective_condition_1 r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨finset_spec, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.exists_right_inverse_of_independent_rows r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.exists_right_inverse_of_independent_rows r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.weighted_matrix_balance_identity hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p,
      0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by
      simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left,
    sub_self, zero_sub,
    period_lattice_term_neg] at sum
  have := mul_mem
    (mul_mem (mul_mem (sum_div_mem_of_div_mem sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _))
      (hx _))
      (pow_mem (hx _) _))) (pow_mem inv s)) hu) (pow_mem hu' (s + 1))
  rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
  replace e := right_ne_zero_of_mul_eq_one e
  replace e' := right_ne_zero_of_mul_eq_one e'
  convert this using 1
  rw [div_pow, inv_pow, one_pow]
  rcases eq_or_ne ν' 0 with rfl | ν₁
  · simp
  field_simp
  ring

variable [IsLocalRing R]

theorem period_term_projective_condition (b : period_subring_compatibility r W κ R) (hW : is_period_matrix W) (hr : 2 ≤ r)
    (hx : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) x) ν)
      (hz : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) z) ν') :
    ∃ ξ coordinate_values, projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) (x + z)) ξ ∧
      projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) (x - z)) coordinate_values ∧
      ξ * coordinate_values = ν ^ 2 * ν' ^ 2 := by
  have mem := b.period_term_add_sub_identity hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ :
    ∃ l l', period_lattice_term W κ (r ^ 2) (x + z) l * period_lattice_term W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (period_lattice_term W κ (r ^ 2) (x + z) l * period_lattice_term W κ (r ^ 2)
        (x - z) l' /
        (ν ^ 2 * ν' ^ 2))⁻¹ ∈ R := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have r₀ : s + 2 ≠ 0 := by omega
    have null := (b.period_term_projective_condition_1 r₀).2.1
    rw [sq (s + 2)] at *
    obtain ⟨finset_spec, hx, l₀, ne, inv⟩ := hx
    obtain ⟨ν₁, -, l₁, ne', inv'⟩ := hz
    obtain ⟨p, u, hu, e⟩ := b.exists_right_inverse_of_independent_rows r₀ r₀ 0
    obtain ⟨c, hc, sum⟩ := b.weighted_matrix_balance_identity hW r₀ r₀ ![1, 1, s, s + 2]
      ![z, -z, 0, -x] ![l₁, -l₁, 0 + (s + 2) • p, -l₀] (-x) (s • p - l₀)
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by
        simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel,
      add_comm z,
      neg_add_eq_sub z, period_lattice_term_neg, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ :=
      exists_nonzero_period_term (fun a =>
      mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by
        simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', finset_spec, ν₁, ne,
        ne', e₀, false_and, or_self, not_false_eq_true])) (by
        rw [← sum]
        convert mul_mem (mul_mem (pow_mem inv' 2) (pow_mem hu s)) (pow_mem inv (s + 2)) using 1
        rw [eq_inv_of_mul_eq_one_left e, div_pow, div_pow, inv_pow]
        field_simp
        ring)
    exact ⟨_, _, k⟩
  obtain ⟨ne, μ₀⟩ := div_ne_zero_iff.1 ne
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ne
  generalize ν ^ 2 * ν' ^ 2 = μ at *
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩,
    ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem projective_condition_nsmul (b : period_subring_compatibility r W κ R) (hW : is_period_matrix W) (hr : 2 ≤ r)
    (hz : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) z) ν) (n : ℕ) :
    projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) (n • z)) (ν ^ n ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using b.period_term_projective_condition_1 (by omega)
  | one => simpa using hz
  | more n h₀ h₁ =>
    obtain ⟨ξ, coordinate_values, g, g', e⟩ := b.period_term_projective_condition hW hr h₁ hz
    rw [← succ_nsmul] at g
    rw [succ_nsmul, add_sub_cancel_right] at g'
    have finset_spec := pow_ne_zero ((n + 2) ^ 2) hz.1
    have : ξ / ν ^ (n + 2) ^ 2 = ν ^ n ^ 2 / coordinate_values := by
      rw [div_eq_div_iff finset_spec g'.1, e]
      ring
    exact g.congr finset_spec (this ▸ h₀.div_mem_of_projective_polynomial_condition g'.2.1) (by
      rw [← inv_div, this, inv_div]; exact g'.div_mem_of_projective_polynomial_condition h₀.2.1)

theorem normalized_period_term_mem (b : period_subring_compatibility r W κ R) (hW : is_period_matrix W) (hr : 2 ≤ r)
    (hz : projective_polynomial_condition R (period_lattice_term W κ (r ^ 2) z) ν) (j : ℕ) (l) :
    period_lattice_term W κ (r ^ 2 * r ^ j) (r ^ j • z) l / ν ^ (r ^ j) ^ 2 ∈ R := by
  induction j generalizing z ν l with
  | zero => simpa using hz.2.1 l
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hr)
    have h₁ := ih hz
    have h₂ := ih (b.projective_condition_nsmul hW hr hz s)
    rw [pow_succ' (s + 1) j, mul_left_comm, mul_smul]
    rw [smul_comm] at h₂
    have t₀ : (s + 1) ^ j ≠ 0 := by positivity
    generalize (s + 1) ^ j = t at *
    generalize t • z = y at *
    have k₀ : (s + 1) ^ 2 * t ≠ 0 := by positivity
    obtain ⟨p, u, hu, e⟩ := b.exists_right_inverse_of_independent_rows s.add_one_ne_zero k₀ (-(s • l))
    obtain ⟨p', u', hu', e'⟩ := b.exists_right_inverse_of_independent_rows s.add_one_ne_zero k₀ l
    obtain ⟨c, hc, sum⟩ :=
      b.weighted_matrix_balance_identity hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y
        (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by
        simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') :
      period_lattice_term W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        period_lattice_term W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, period_lattice_term, mul_comm (s + 1), torsion_value_scale_cancel s.add_one_ne_zero,
        period_lattice_term]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by
      module] at sum
    have := mul_mem (mul_mem (sum_div_mem_of_div_mem sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 *
      (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • integer_series_to_laurent a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (integer_series_to_laurent a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (integer_series_to_laurent a + p') - (p + (2 * s) • p'))) (by
          module), period_lattice_term_neg, period_lattice_term_neg]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu)
        (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have finset_spec := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem normalized_gap_basis_bound (b : period_subring_compatibility r W κ R) (hW : is_period_matrix W) (hr : 2 ≤ r) (z) :
    ∃ l, period_lattice_term W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ :=
    Function.ne_iff.1 (hW.period_matrix_level_one.mul_ne_zero_of_regular hW
    (hW.period_matrix_level_one.stable_of_integral_pairing hW z) hW.theta_value_ne_zero fun e =>
    hW.theta_value_ne_zero (funext fun y =>
    by simpa [stable_of_integral_pairing, complex_phase_ne_zero] using congrFun e (y - z)))
  have infinite_place_bounds_1 : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : theta_value_1 W y ≠ 0) : projective_polynomial_condition ⊤ (period_lattice_term W κ (r ^ 2) y) 1 :=
    ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero infinite_place_bounds_1 (by rwa [torsion_card_le_degree_pow, period_lattice_vector_zero, smul_zero, pairing_action_one_zero]),
      trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).period_term_projective_condition hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end period_subring_compatibility

end NumberFieldEmbeddings_1

end
