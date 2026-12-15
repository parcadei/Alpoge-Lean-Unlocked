import Mathlib
import P.PeriodCurveEqMarkedCurve_M98554
import P.ExistsBoundedLocalIdealExpansion_M91288
import P.InterpolationBoundOfHeight_M36872

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2

open Polynomial WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U

noncomputable section

example (l : ℂ) (P : (MarkedLabel l).toAffine.Point) : ((MarkedLabel l).toAffine⁄ℂ).Point := P

theorem adic_pushout_point_eq_self (l : ℂ) (T : (MarkedLabel l).toAffine.Point) : residue_matrix_condition_6.V.eval_eq_zero_of_aeval_eq_zero_of_indep l ℂ T = T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

section subspace_weight

variable (l : ℂ) (L : PeriodPair)

theorem period_point_sub (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b) (a b : ℂ) :
    point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a - b) = point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a - point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b := by
  have := log_height_add_le_of_finrank_le (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem weierstrass_marked_value_relation (exists_det_difference_representation : ∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) :
    ∃ h : (MarkedLabel l).toAffine.Nonsingular (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z) (period_pair_function L z),
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = .some _ _ h := by
  have eva_108 : point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z ≠ 0 := fun h0 => hz ((exists_det_difference_representation z).mp h0)
  unfold point_of_period_pair at eva_108 ⊢
  split_ifs at eva_108 ⊢ with hc
  · exact ⟨hc.2, rfl⟩
  · exact absurd rfl eva_108

theorem period_point_remainder (exists_det_difference_representation : ∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : definable_exists_of_reindexing (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) = shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) z ∧
      residue_matrix_condition_6.V.derivation_expansion_with_integral_remainder (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z) = period_pair_function L z := by
  obtain ⟨h, e⟩ := weierstrass_marked_value_relation l L exists_det_difference_representation z hz
  rw [e]; exact ⟨rfl, rfl⟩

theorem deriv_weierstrass_p_half_period_eq_zero (w : ℂ) (hw : w ∈ L.lattice) : PeriodPair.derivWeierstrassP L (w / 2) = 0 := by
  have h1 := PeriodPair.derivWeierstrassP_sub_coe L (w / 2) ⟨w, hw⟩
  have h2 := PeriodPair.derivWeierstrassP_neg L (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination -h1 / 2

theorem simple_root_of_nonsingular (x : ℂ) (h : (MarkedLabel l).toAffine.Nonsingular x 0) :
    x * (x - 1) * (x - l) = 0 ∧ 3 * x ^ 2 - 2 * (1 + l) * x + l ≠ 0 := by
  rw [nonsingular_iff'] at h
  obtain ⟨he, hn⟩ := h
  rw [equation_iff] at he
  simp only [MarkedLabel, exists_adjoin_generator_smul_sq] at he hn
  refine ⟨by linear_combination -he, ?_⟩
  rcases hn with hn | hn
  · intro h0; apply hn; linear_combination -h0
  · simp at hn

theorem period_pair_kernel_criterion (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b)
    (exists_det_difference_representation : ∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) : l ≠ 0 ∧ l ≠ 1 := by
  have mat_110 : ∀ a b : ℚ, (a.den = 1 → False) ∨ (b.den = 1 → False) →
      ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) ∉ L.lattice := by
    intro a b hab hm
    rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hm
    rcases hab with h | h
    · exact h hm.1
    · exact h hm.2
  have hden : ((1 : ℚ) / 2).den = 1 → False := by norm_num
  have h_loc_15074 : ((-1 : ℚ) / 2).den = 1 → False := by norm_num
  have h_loc_14399 : ((0 : ℚ)).den = 1 := rfl
  set u1 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂
  set mem_subfield_of_algebraic_sequence : ℂ := ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  set triple_sub_one_mul_eq_zero : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  have n1 : u1 ∉ L.lattice := mat_110 _ _ (Or.inl hden)
  have power_growth_estimate_of_le_pow : mem_subfield_of_algebraic_sequence ∉ L.lattice := mat_110 _ _ (Or.inr hden)
  have polynomial_bound_by_sixth_power : triple_sub_one_mul_eq_zero ∉ L.lattice := mat_110 _ _ (Or.inl hden)
  have hypersurface_presentation_fst_snd : u1 - mem_subfield_of_algebraic_sequence ∉ L.lattice := by
    have := mat_110 (1 / 2) (-1 / 2) (Or.inl hden); intro hm; apply this; convert hm using 1
    simp only [u1, mem_subfield_of_algebraic_sequence]; push_cast; ring
  have h_loc_2434 : u1 - triple_sub_one_mul_eq_zero ∉ L.lattice := by
    have := mat_110 0 (-1 / 2) (Or.inr h_loc_15074); intro hm; apply this; convert hm using 1
    simp only [u1, triple_sub_one_mul_eq_zero]; push_cast; ring
  have h_loc_10939 : mem_subfield_of_algebraic_sequence - triple_sub_one_mul_eq_zero ∉ L.lattice := by
    have := mat_110 (-1 / 2) 0 (Or.inl h_loc_15074); intro hm; apply this; convert hm using 1
    simp only [mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero]; push_cast; ring
  have frame_residual : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) → period_pair_function L u = 0 := by
    rintro u - ⟨w, hw, rfl⟩
    simp [period_pair_function, deriv_weierstrass_p_half_period_eq_zero L w hw]
  have definable_exists_bounded_degree : ∃ w ∈ L.lattice, u1 = w / 2 := ⟨L.ω₁, L.ω₁_mem_lattice, by simp [u1]; ring⟩
  have analytic_matrix_criterion : ∃ w ∈ L.lattice, mem_subfield_of_algebraic_sequence = w / 2 := ⟨L.ω₂, L.ω₂_mem_lattice, by simp [mem_subfield_of_algebraic_sequence]; ring⟩
  have exists_double_option_extension : ∃ w ∈ L.lattice, triple_sub_one_mul_eq_zero = w / 2 :=
    ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice, by simp [triple_sub_one_mul_eq_zero]; ring⟩
  have pt : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) →
      shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) u * (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) u - 1) * (shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) u - l) = 0 ∧
      3 * shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) u ^ 2 - 2 * (1 + l) * shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) u + l ≠ 0 := by
    intro u hu hw
    obtain ⟨h, -⟩ := weierstrass_marked_value_relation l L exists_det_difference_representation u hu
    rw [frame_residual u hu hw] at h
    exact simple_root_of_nonsingular l _ h
  have dist : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice → u - v ∉ L.lattice →
      (∃ w ∈ L.lattice, u = w / 2) → (∃ w ∈ L.lattice, v = w / 2) →
      shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) u ≠ shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) v := by
    intro u v hu wed_100 huv hwu hwv he
    apply huv
    rw [← exists_det_difference_representation, period_point_sub l L log_height_add_le_of_finrank_le]
    obtain ⟨h1, e1⟩ := weierstrass_marked_value_relation l L exists_det_difference_representation u hu
    obtain ⟨h2, e2⟩ := weierstrass_marked_value_relation l L exists_det_difference_representation v wed_100
    rw [e1, e2, sub_eq_zero]
    simp only [frame_residual u hu hwu, frame_residual v wed_100 hwv] at h1 h2 ⊢
    congr 1
  obtain ⟨p1, bracket_quadratic_form_le⟩ := pt u1 n1 definable_exists_bounded_degree
  obtain ⟨p2, definable_formula_exists_arrays⟩ := pt mem_subfield_of_algebraic_sequence power_growth_estimate_of_le_pow analytic_matrix_criterion
  obtain ⟨projection_eq_of_bracket_eq_zero, eva_104⟩ := pt triple_sub_one_mul_eq_zero polynomial_bound_by_sixth_power exists_double_option_extension
  have prime_condition_of_height_bounds := dist u1 mem_subfield_of_algebraic_sequence n1 power_growth_estimate_of_le_pow hypersurface_presentation_fst_snd definable_exists_bounded_degree analytic_matrix_criterion
  have h_loc_1301 := dist u1 triple_sub_one_mul_eq_zero n1 polynomial_bound_by_sixth_power h_loc_2434 definable_exists_bounded_degree exists_double_option_extension
  have h_loc_1635 := dist mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power h_loc_10939 analytic_matrix_criterion exists_double_option_extension
  generalize shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) u1 = x1 at *
  generalize shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) mem_subfield_of_algebraic_sequence = deformed_anticommutator at *
  generalize shifted_weierstrass_value L (exists_adjoin_generator_smul_sq l) triple_sub_one_mul_eq_zero = cubic_parameter_bound at *
  constructor
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 0) = 0 → 3 * x ^ 2 - 2 * (1 + 0) * x + 0 ≠ 0 → x = 1 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact absurd (by rw [hx]; ring) hx'
        · linear_combination hx
      · exact absurd (by rw [sub_zero] at hx; rw [hx]; ring) hx'
    exact prime_condition_of_height_bounds ((c x1 p1 bracket_quadratic_form_le).trans (c deformed_anticommutator p2 definable_formula_exists_arrays).symm)
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 1) = 0 → 3 * x ^ 2 - 2 * (1 + 1) * x + 1 ≠ 0 → x = 0 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact hx
        · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
      · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
    exact prime_condition_of_height_bounds ((c x1 p1 bracket_quadratic_form_le).trans (c deformed_anticommutator p2 definable_formula_exists_arrays).symm)

def marked_curve_uniformization (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b) : ℂ →+ (MarkedLabel l).toAffine.Point :=
  AddMonoidHom.mk' (point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) log_height_add_le_of_finrank_le

variable (L' : PeriodPair)

theorem period_kernel_eq_lattice_map (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b) :
    period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) = L'.lattice.toAddSubgroup.map (marked_curve_uniformization l L log_height_add_le_of_finrank_le) := by
  unfold period_kernel_subgroup
  have : point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) '' (L'.lattice : Set ℂ) =
      ((L'.lattice.toAddSubgroup.map (marked_curve_uniformization l L log_height_add_le_of_finrank_le) : AddSubgroup _) : Set _) := by
    rw [AddSubgroup.coe_map]; rfl
  rw [this, AddSubgroup.closure_eq]

theorem mem_period_kernel_iff_1 (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b) (T : (MarkedLabel l).toAffine.Point) :
    T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) ↔ ∃ w ∈ L'.lattice, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) w = T := by
  rw [period_kernel_eq_lattice_map l L L' log_height_add_le_of_finrank_le, AddSubgroup.mem_map]
  rfl

theorem exists_mul_mem_of_map_mem (h_le_2234 : L.lattice ≤ L'.lattice) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ L'.lattice, (d : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h_le_2234 L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h_le_2234 L.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ := by simp [M, hab]
  have h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ := by simp [M, hce]
  have hd := interpolation_bound_of_height L L' M h0 h1
  have hm := period_lattice_matrix_relation L L' M h0 h1 1 one_ne_zero M (fun i j => by simp)
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hd, fun w hw => ?_⟩
  have := hm w hw
  rw [one_mul] at this
  rcases Int.natAbs_eq M.det with h | h
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = ((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [e1]; exact this
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = -((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [e1, neg_mul]; exact L.lattice.neg_mem this

theorem marked_period_lattice_kernel (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b)
    (exists_det_difference_representation : ∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) (a b : ℂ) :
    point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a = point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b ↔ a - b ∈ L.lattice := by
  rw [← exists_det_difference_representation, period_point_sub l L log_height_add_le_of_finrank_le, sub_eq_zero]

theorem marked_period_kernel_criterion (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b)
    (exists_det_difference_representation : ∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) (h_le_2234 : L.lattice ≤ L'.lattice) :
    Finite (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) := by
  obtain ⟨d, hd, hdm⟩ := exists_mul_mem_of_map_mem L L' h_le_2234
  have hsub : (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) : Set _) ⊆
      (fun p : ℕ × ℕ => point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) ((p.1 : ℂ) * L'.ω₁ + (p.2 : ℂ) * L'.ω₂)) ''
        ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro T hT
    obtain ⟨w, hw, rfl⟩ := (mem_period_kernel_iff_1 l L L' log_height_add_le_of_finrank_le T).mp hT
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    refine ⟨((m % d).toNat, (n % d).toNat), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have a1 := Int.emod_lt_of_pos m hd'
      have a2 := Int.emod_lt_of_pos n hd'
      have evr_100 := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by omega)
      have blm_100 := Int.emod_nonneg n (show (d : ℤ) ≠ 0 by omega)
      constructor <;> omega
    · simp only
      rw [marked_period_lattice_kernel l L log_height_add_le_of_finrank_le exists_det_difference_representation]
      have em : (((m % d).toNat : ℕ) : ℂ) = ((m % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have en : (((n % d).toNat : ℕ) : ℂ) = ((n % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [em, en]
      have := hdm ((-(m / d) : ℤ) * L'.ω₁ + (-(n / d) : ℤ) * L'.ω₂)
        (PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩)
      convert this using 1
      have hm' : ((m % d : ℤ) : ℂ) = (m : ℂ) - (d : ℂ) * ((m / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      have hn' : ((n % d : ℤ) : ℂ) = (n : ℂ) - (d : ℂ) * ((n / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [hm', hn']; push_cast; ring
  exact Set.finite_coe_iff.mpr (((Finset.range d ×ˢ Finset.range d).finite_toSet.image _).subset hsub)

open Classical in
def rep (T : (MarkedLabel l).toAffine.Point) : ℂ :=
  if h : ∃ w ∈ L'.lattice, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) w = T then h.choose else 0

theorem period_kernel_mem_consequence (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b) (T : (MarkedLabel l).toAffine.Point)
    (hT : T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l)) :
    rep l L L' T ∈ L'.lattice ∧ point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (rep l L L' T) = T := by
  have h := (mem_period_kernel_iff_1 l L L' log_height_add_le_of_finrank_le T).mp hT
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem period_point_relation (log_height_add_le_of_finrank_le : ∀ a b : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) (a + b) =
      point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) a + point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) b)
    (exists_det_difference_representation : ∀ z : ℂ, point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) z = 0 ↔ z ∈ L.lattice) (h_le_2234 : L.lattice ≤ L'.lattice)
    (hfin : (period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) : Set (MarkedLabel l).toAffine.Point).Finite)
    (F : ℂ → ℂ) (a : ℂ) (hF : HasSum (fun w : L'.lattice => F w) a) :
    a = ∑ T ∈ hfin.toFinset, ∑' u : L.lattice, F (rep l L L' T + u) := by
  classical
  have h1 := hF.tsum_fiberwise (fun w : L'.lattice => point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) w)
  have hG : ∀ T, (∑' b : (fun w : L'.lattice => point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) w) ⁻¹' {T}, F b) =
      if T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0 := by
    intro T
    split_ifs with hT
    · obtain ⟨hw, hψ⟩ := period_kernel_mem_consequence l L L' log_height_add_le_of_finrank_le T hT
      let e : L.lattice ≃ ((fun w : L'.lattice => point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) w) ⁻¹' {T}) :=
        { toFun := fun u => ⟨⟨rep l L L' T + u, L'.lattice.add_mem hw (h_le_2234 u.2)⟩, by
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              rw [log_height_add_le_of_finrank_le, hψ, (exists_det_difference_representation _).mpr u.2, add_zero]⟩
          invFun := fun b => ⟨(b : ℂ) - rep l L L' T, by
              rw [← marked_period_lattice_kernel l L log_height_add_le_of_finrank_le exists_det_difference_representation, hψ]
              exact b.2⟩
          left_inv := fun u => by ext; simp
          right_inv := fun b => by ext; simp }
      rw [← e.tsum_eq]
      rfl
    · have : IsEmpty ((fun w : L'.lattice => point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) w) ⁻¹' {T}) :=
        ⟨fun b => hT ((mem_period_kernel_iff_1 l L L' log_height_add_le_of_finrank_le T).mpr ⟨b.1.1, b.1.2, b.2⟩)⟩
      exact tsum_empty
  have h2 : HasSum (fun T => if T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) then
      ∑' u : L.lattice, F (rep l L L' T + u) else 0) a := by
    have h_loc_24996 : (fun T => if T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) =
        fun c => ∑' b : (fun w : L'.lattice => point_of_period_pair L (exists_adjoin_generator_smul_sq l) (MarkedLabel l) w) ⁻¹' {c}, F b :=
      funext fun T => (hG T).symm
    rw [h_loc_24996]; exact h1
  have h3 : HasSum (fun T =>
      if T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0)
      (∑ T ∈ hfin.toFinset, if T ∈ period_kernel_subgroup L L' (exists_adjoin_generator_smul_sq l) (MarkedLabel l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun T hT => by rw [if_neg]; simpa using hT)
  rw [h2.unique h3]
  apply Finset.sum_congr rfl
  intro T hT
  rw [if_pos (by simpa using hT)]

omit L' in
theorem tsum_shifted_lattice_eq_weierstrass_sub (z w : ℂ) :
    ∑' u : L.lattice, (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2) =
      PeriodPair.weierstrassP L (z - w) - PeriodPair.weierstrassP L w := by
  have h1 := L.hasSum_weierstrassP (z - w)
  have h2 := L.hasSum_weierstrassP (-w)
  have h3 := h1.sub h2
  rw [PeriodPair.weierstrassP_neg] at h3
  have h_loc_24996 : (fun u : L.lattice => (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2)) =
      fun b : L.lattice => 1 / (z - w - b) ^ 2 - 1 / (b : ℂ) ^ 2 - (1 / (-w - b) ^ 2 - 1 / (b : ℂ) ^ 2) := by
    funext u
    have e1 : z - (w + u) = z - w - u := by ring
    have e2 : (w + (u : ℂ)) ^ 2 = (-w - u) ^ 2 := by ring
    rw [e1, e2]
    ring
  rw [h_loc_24996]
  exact h3.tsum_eq

omit L' in
theorem tsum_shifted_lattice_eq_deriv_weierstrass (z w : ℂ) :
    ∑' u : L.lattice, (-2 / (z - (w + u)) ^ 3) = PeriodPair.derivWeierstrassP L (z - w) := by
  have h1 := L.hasSum_derivWeierstrassP (z - w)
  have h_loc_24996 : (fun u : L.lattice => (-2 / (z - (w + u)) ^ 3)) =
      fun b : L.lattice => -2 / (z - w - b) ^ 3 := by
    funext u; rw [sub_sub]
  rw [h_loc_24996]
  exact h1.tsum_eq

end subspace_weight

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2
