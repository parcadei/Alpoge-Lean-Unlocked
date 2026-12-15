import Mathlib
import P.AlgebraicRatioApproximation_M81238

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix Complex NumberField finite_scale_index.indexed_polynomial_row
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le)
open E (Equ_100 PeriodIsogenyData complex_linear_map_of_rational)

section h_arg_4576
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem recursive_degree_bound_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : transform_compatible m ℚ_[l]} (hA : recursive_degree_bound_1 a A) (hB : recursive_degree_bound_1 b B) :
    recursive_degree_bound_1 (a * b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha

theorem recursive_degree_bound_add {a : ℝ} {A B : transform_compatible m ℚ_[l]} (hA : recursive_degree_bound_1 a A) (hB : recursive_degree_bound_1 a B) : recursive_degree_bound_1 a (A + B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem degree_bound_finset_sum {ι : Type} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (f : ι → transform_compatible m ℚ_[l])
    (h : ∀ i ∈ s, recursive_degree_bound_1 a (f i)) : recursive_degree_bound_1 a (∑ i ∈ s, f i) := by
  intro j k
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun i hi => h i hi j k)

theorem degree_bound_nat_cast (c : ℕ) : recursive_degree_bound_1 1 ((c : transform_compatible m ℚ_[l])) := by
  intro i j
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply]
  split_ifs
  · simpa using Padic.norm_int_le_one (p := l) (c : ℤ)
  · simp

theorem recursive_degree_bound_pow {A : transform_compatible m ℚ_[l]} (hA : recursive_degree_bound_1 1 A) (k : ℕ) : recursive_degree_bound_1 1 (A ^ k) := by
  induction k with
  | zero => simpa using degree_bound_nat_cast (l := l) (m := m) 1
  | succ k ih => rw [pow_succ]; simpa using recursive_degree_bound_mul zero_le_one zero_le_one ih hA

theorem recursive_degree_bound_sub_pow_of_commute {ε δ : transform_compatible m ℚ_[l]} {E : ℝ} (hE : 1 ≤ E) (hε : recursive_degree_bound_1 E ε) (h_loc_6186 : ε * ε = ε)
    (hδ : recursive_degree_bound_1 1 δ) (hc : Commute ε δ) (N : ℕ) : recursive_degree_bound_1 E ((ε - δ) ^ N) := by
  rw [sub_eq_add_neg, (hc.neg_right).add_pow]
  apply degree_bound_finset_sum _ (by linarith)
  intro k _
  have h1 : recursive_degree_bound_1 1 ((-δ) ^ (N - k)) := recursive_degree_bound_pow (fun i j => by simpa using hδ i j) _
  have h2 : recursive_degree_bound_1 1 ((N.choose k : transform_compatible m ℚ_[l])) := degree_bound_nat_cast _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    intro i j
    exact ((recursive_degree_bound_mul zero_le_one zero_le_one h1 h2) i j).trans (by simpa using hE)
  · rw [IsIdempotentElem.pow_eq h_loc_6186 hk.ne']
    have := recursive_degree_bound_mul (by linarith) zero_le_one (recursive_degree_bound_mul (by linarith) zero_le_one hε h1) h2
    simpa using this

theorem exists_prime_fraction_approximation (c : ℚ_[l]) : ∃ (k s : ℕ), ‖c - (((k : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l])‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hlo_200 : (0 : ℝ) < l := by linarith
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt ‖c‖ hl
  have hz : ‖(l : ℚ_[l]) ^ s * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  set z : ℤ_[l] := ⟨_, hz⟩ with h_arg_1171
  refine ⟨PadicInt.appr z s, s, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ s).mpr (PadicInt.appr_spec s z)
  rw [PadicInt.norm_def] at h
  have level_ne_one : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have key : c - (((PadicInt.appr z s : ℚ) / (l : ℚ) ^ s : ℚ) : ℚ_[l]) =
      ((z - (PadicInt.appr z s : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) / (l : ℚ_[l]) ^ s := by
    rw [PadicInt.coe_sub, h_arg_1171]
    push_cast
    field_simp
  rw [key, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  calc _ ≤ (l : ℝ) ^ (-(s : ℤ)) * (l : ℝ) ^ s := by gcongr
    _ = 1 := by rw [_root_.zpow_neg, _root_.zpow_natCast, inv_mul_cancel₀ (by positivity)]

theorem prime_power_mul_fraction_integral (a : ℤ) (t e : ℕ) (h : ‖((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l])‖ ≤ (l : ℝ) ^ e) :
    ∃ z : ℤ, (l : ℚ) ^ e * ((a : ℚ) / (l : ℚ) ^ t) = z := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hlq : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rcases le_or_gt t e with hte | hte
  · refine ⟨a * (l : ℤ) ^ (e - t), ?_⟩
    push_cast
    rw [← Nat.sub_add_cancel hte, pow_add, Nat.add_sub_cancel]
    field_simp
  · have h2 : ‖((a : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-((t - e : ℕ) : ℤ)) := by
      have hc : ((((a : ℚ) / (l : ℚ) ^ t : ℚ)) : ℚ_[l]) = (a : ℚ_[l]) / (l : ℚ_[l]) ^ t := by
        push_cast; ring
      rw [hc, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at h
      rw [_root_.zpow_neg, _root_.zpow_natCast]
      have ht : (l : ℝ) ^ t = (l : ℝ) ^ (t - e) * (l : ℝ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel hte.le]
      rw [ht] at h
      have hpos : (0 : ℝ) < (l : ℝ) ^ (t - e) := pow_pos hl _
      have h_lt_64 : (0 : ℝ) < (l : ℝ) ^ e := pow_pos hl _
      rw [← one_div, le_div_iff₀ hpos]
      have h' : (‖(a : ℚ_[l])‖ * (l : ℝ) ^ (t - e)) * (l : ℝ) ^ e ≤ 1 * (l : ℝ) ^ e := by
        rw [one_mul, mul_assoc]; exact h
      exact le_of_mul_le_mul_right h' h_lt_64
    obtain ⟨z, hz⟩ := (Padic.norm_int_le_pow_iff_dvd a (t - e)).mp h2
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    rw [← Nat.sub_add_cancel hte.le, pow_add, Nat.add_sub_cancel]
    field_simp

theorem rational_matrix_map_mul (A B : transform_compatible m ℚ) : (complex_linear_map_of_rational (A * B) : transform_compatible m ℚ_[l]) = complex_linear_map_of_rational A * complex_linear_map_of_rational B := by
  ext i j
  simp [complex_linear_map_of_rational, Matrix.mul_apply]

theorem rational_matrix_extension_add (A B : transform_compatible m ℚ) : (complex_linear_map_of_rational (A + B) : transform_compatible m ℚ_[l]) = complex_linear_map_of_rational A + complex_linear_map_of_rational B := by
  ext i j
  simp [complex_linear_map_of_rational]

theorem rational_matrix_map_smul (q : ℚ) (A : transform_compatible m ℚ) : (complex_linear_map_of_rational (q • A) : transform_compatible m ℚ_[l]) = (q : ℚ_[l]) • complex_linear_map_of_rational A := by
  ext i j
  simp [complex_linear_map_of_rational]

theorem rational_matrix_map_pow (A : transform_compatible m ℚ) (N : ℕ) : (complex_linear_map_of_rational (A ^ N) : transform_compatible m ℚ_[l]) = complex_linear_map_of_rational A ^ N := by
  induction N with
  | zero => ext i j; simp [complex_linear_map_of_rational, Matrix.one_apply]; split_ifs <;> simp
  | succ N ih => rw [pow_succ, rational_matrix_map_mul, ih, pow_succ]

theorem rational_matrix_map_sum {ι : Type} (s : Finset ι) (f : ι → transform_compatible m ℚ) :
    (complex_linear_map_of_rational (∑ i ∈ s, f i) : transform_compatible m ℚ_[l]) = ∑ i ∈ s, complex_linear_map_of_rational (f i) := by
  ext i j
  simp [complex_linear_map_of_rational, Matrix.sum_apply]

theorem degree_bound_integer_matrix (A : transform_compatible m ℤ) : recursive_degree_bound_1 1 (complex_linear_map_of_rational (pairing_condition_of_abs_det_le A) : transform_compatible m ℚ_[l]) := by
  intro i j
  simpa [complex_linear_map_of_rational, pairing_condition_of_abs_det_le] using Padic.norm_int_le_one (p := l) (A i j)

end h_arg_4576

theorem number_field_prime_criterion : adic_idempotent_span_condition := by
  intro F _ _ m ω l _ ε hO hε local_valuation_transfer_of_variable_family
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro i; exact i.elim0
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlo_200 : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have level_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have analytic_condition_12 : ∀ a ∈ complex_linear_map_of_rational (l := l) '' Set.range ω, ∀ b ∈ complex_linear_map_of_rational (l := l) '' Set.range ω, Commute a b := by
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩ _ ⟨_, ⟨g, rfl⟩, rfl⟩
    show _ * _ = _ * _
    rw [← rational_matrix_map_mul, ← rational_matrix_map_mul, ← map_mul, ← map_mul, mul_comm]
  have hcomm : ∀ a ∈ Submodule.span ℚ_[l] (complex_linear_map_of_rational (l := l) '' Set.range ω), ∀ q ∈ complex_linear_map_of_rational (l := l) '' Set.range ω,
      Commute a q := by
    intro a ha q hq
    induction ha using Submodule.span_induction with
    | mem x hx => exact analytic_condition_12 x hx q hq
    | zero => exact Commute.zero_left q
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  have hmul : ∀ f : F, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : F) * f) := by
    intro f
    have h1 : IsAlgebraic ℤ f :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic f)
    obtain ⟨d, hd, hi⟩ := IsAlgebraic.exists_integral_multiple h1
    exact ⟨d, hd, by simpa [zsmul_eq_mul] using hi⟩
  obtain ⟨r, c, g, hsum⟩ := Submodule.mem_span_set'.mp hε
  have hg : ∀ i, ∃ y : F, (complex_linear_map_of_rational (ω y) : transform_compatible m ℚ_[l]) = (g i : transform_compatible m ℚ_[l]) := by
    intro i; obtain ⟨_, ⟨y, rfl⟩, h⟩ := (g i).2; exact ⟨y, h⟩
  choose f hf using hg
  choose d has_matrix_derivative_at_ratio hdi using fun i => hmul (f i)
  let b : Fin r → 𝓞 F := fun i => ⟨(d i : F) * f i, hdi i⟩
  have hbv : ∀ i, ((b i : 𝓞 F) : F) = (d i : F) * f i := fun i => rfl
  let c' : Fin r → ℚ_[l] := fun i => c i / (d i : ℚ_[l])
  have h_loc_13754 : ∀ (z : ℤ) (A : transform_compatible m ℚ), (complex_linear_map_of_rational ((z : transform_compatible m ℚ) * A) : transform_compatible m ℚ_[l]) = (z : ℚ_[l]) • complex_linear_map_of_rational A := by
    intro z A
    rw [show ((z : transform_compatible m ℚ) * A) = z • A by rw [zsmul_eq_mul]]
    ext i j
    simp only [complex_linear_map_of_rational, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [zsmul_eq_mul]
    push_cast
    ring
  have h_loc_1341 : ∀ (z : ℕ) (A : transform_compatible m ℚ), (complex_linear_map_of_rational ((z : transform_compatible m ℚ) * A) : transform_compatible m ℚ_[l]) = (z : ℚ_[l]) • complex_linear_map_of_rational A := by
    intro z A
    rw [show ((z : transform_compatible m ℚ) * A) = z • A by rw [nsmul_eq_mul]]
    ext i j
    simp only [complex_linear_map_of_rational, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hε' : ε = ∑ i, c' i • (complex_linear_map_of_rational (ω (b i)) : transform_compatible m ℚ_[l]) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (complex_linear_map_of_rational (ω ((b i : 𝓞 F) : F)) : transform_compatible m ℚ_[l]) = (d i : ℚ_[l]) • (g i : transform_compatible m ℚ_[l]) := by
      rw [hbv, map_mul, map_intCast, h_loc_13754, hf i]
    have hd : (d i : ℚ_[l]) ≠ 0 := by exact_mod_cast has_matrix_derivative_at_ratio i
    rw [h1, smul_smul]
    congr 1
    simp only [c']
    field_simp
  choose k s galois_compatibility_of_surjective_hom using fun i => exists_prime_fraction_approximation (l := l) (c' i)
  let q : Fin r → ℚ := fun i => (k i : ℚ) / (l : ℚ) ^ s i
  let x : F := ∑ i, (q i : F) * (b i : F)
  let S : ℕ := ∑ i, s i
  have hsle : ∀ i, s i ≤ S := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  let y : 𝓞 F := ∑ i, ((k i * l ^ (S - s i) : ℕ) : 𝓞 F) * b i
  have hyx : ((y : 𝓞 F) : F) = ((l ^ S : ℕ) : F) * x := by
    simp only [y, x, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hS : (l : F) ^ S = (l : F) ^ (S - s i) * (l : F) ^ (s i) := by
      rw [← pow_add, Nat.sub_add_cancel (hsle i)]
    have h_loc_20849 : (l : F) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    simp only [q]
    push_cast
    rw [hS]
    field_simp
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖ε i j‖) level_ne_one
  have h_integrable_29 : recursive_degree_bound_1 ((l : ℝ) ^ e) ε := by
    intro i j
    refine le_trans ?_ he.le
    calc ‖ε i j‖ ≤ ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (ε i j)) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ‖ε i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖ε i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have he1 : (1 : ℝ) ≤ (l : ℝ) ^ e := one_le_pow₀ level_ne_one.le
  let Q : transform_compatible m ℚ_[l] := complex_linear_map_of_rational (ω x)
  have h_le_6457 : Q = ∑ i, ((q i : ℚ) : ℚ_[l]) • (complex_linear_map_of_rational (ω (b i)) : transform_compatible m ℚ_[l]) := by
    simp only [Q, x]
    rw [map_sum, rational_matrix_map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlo_171 : ω ((q i : ℚ) : F) = algebraMap ℚ (transform_compatible m ℚ) (q i) := by
      rw [← eq_ratCast (algebraMap ℚ F) (q i)]
      exact ω.toRatAlgHom.commutes (q i)
    rw [map_mul, hlo_171, ← Algebra.smul_def, rational_matrix_map_smul]
  let δ := ε - Q
  have h_loc_8773 : δ = ∑ i, (c' i - ((q i : ℚ) : ℚ_[l])) • (complex_linear_map_of_rational (ω (b i)) : transform_compatible m ℚ_[l]) := by
    simp only [δ]
    rw [hε', h_le_6457, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have h_le_140 : recursive_degree_bound_1 1 δ := by
    rw [h_loc_8773]
    apply degree_bound_finset_sum _ zero_le_one
    intro i _
    obtain ⟨A, hA⟩ := hO (b i)
    rw [hA]
    intro u v
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have h2 := degree_bound_integer_matrix (l := l) A u v
    calc _ ≤ 1 * 1 := mul_le_mul (galois_compatibility_of_surjective_hom i) h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have projection_factor_idempotent : Commute ε Q := hcomm ε hε Q ⟨ω x, ⟨x, rfl⟩, rfl⟩
  have hεδ : Commute ε δ := (Commute.refl ε).sub_right projection_factor_idempotent
  have h_loc_7919 : ∀ N : ℕ, recursive_degree_bound_1 ((l : ℝ) ^ e) (Q ^ N) := by
    intro N
    have h_loc_7783 : Q = ε - δ := by simp only [δ]; abel
    rw [h_loc_7783]
    exact recursive_degree_bound_sub_pow_of_commute he1 h_integrable_29 local_valuation_transfer_of_variable_family h_le_140 hεδ N
  have h_loc_576 : ∀ N : ℕ, ∀ i j, ∃ z : ℤ, (l : ℚ) ^ e * ((ω x) ^ N) i j = z := by
    intro N i j
    obtain ⟨A, hA⟩ := hO (y ^ N)
    have hy' : ((y ^ N : 𝓞 F) : F) = ((l ^ (S * N) : ℕ) : F) * x ^ N := by
      have h0 : ((y ^ N : 𝓞 F) : F) = ((y : 𝓞 F) : F) ^ N := map_pow (algebraMap (𝓞 F) F) y N
      rw [h0, hyx, mul_pow]
      push_cast
      rw [pow_mul]
    have h1 : (pairing_condition_of_abs_det_le A) i j = ((l ^ (S * N) : ℕ) : ℚ) * ((ω x) ^ N) i j := by
      rw [← hA, hy', map_mul, map_natCast, map_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
    have h2 : ((ω x) ^ N) i j = (A i j : ℚ) / (l : ℚ) ^ (S * N) := by
      rw [eq_div_iff (pow_ne_zero _ hlo_200)]
      have h3 : (pairing_condition_of_abs_det_le A) i j = (A i j : ℚ) := rfl
      rw [h3] at h1
      push_cast at h1
      rw [h1, mul_comm]
    have h4 := h_loc_7919 N i j
    simp only [Q] at h4
    rw [← rational_matrix_map_pow] at h4
    have h5 : (complex_linear_map_of_rational ((ω x) ^ N) : transform_compatible m ℚ_[l]) i j = ((((ω x) ^ N) i j : ℚ) : ℚ_[l]) := rfl
    rw [h5, h2] at h4
    obtain ⟨z, hz⟩ := prime_power_mul_fraction_integral (l := l) (A i j) (S * N) e h4
    exact ⟨z, by rw [h2]; exact hz⟩
  let φ : transform_compatible m ℤ →ₗ[ℤ] transform_compatible m ℚ :=
    (AddMonoidHom.mk' (fun B : transform_compatible m ℤ => ((l : ℚ) ^ e)⁻¹ • pairing_condition_of_abs_det_le B) (by
      intro B C
      rw [← smul_add]
      congr 1
      ext i j
      simp [pairing_condition_of_abs_det_le])).toIntLinearMap
  have ten_101 : ∀ N : ℕ, (ω x) ^ N ∈ LinearMap.range φ := by
    intro N
    choose z hz using h_loc_576 N
    refine ⟨Matrix.of z, ?_⟩
    ext i j
    have h_le_5681 : ((l : ℚ) ^ e) ≠ 0 := pow_ne_zero _ hlo_200
    show ((l : ℚ) ^ e)⁻¹ * (z i j : ℚ) = _
    rw [← hz i j]
    field_simp
  have hfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map φ
  haveI : IsNoetherian ℤ (LinearMap.range φ) := isNoetherian_of_fg_of_noetherian _ hfg
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ω x} : Set (transform_compatible m ℚ))) ≤ LinearMap.range φ := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    obtain ⟨N, rfl⟩ := Submonoid.mem_closure_singleton.mp hz
    exact ten_101 N
  have h_loc_19493 : IsIntegral ℤ (ω x) :=
    IsIntegral.of_mem_of_fg _ (Submodule.FG.of_le_of_isNoetherian hle) _ (Algebra.subset_adjoin rfl)
  have h_loc_7920 : IsIntegral ℤ x := (isIntegral_algHom_iff ω.toIntAlgHom ω.injective).mp h_loc_19493
  obtain ⟨A, hA⟩ := hO ⟨x, h_loc_7920⟩
  have hA' : ω x = pairing_condition_of_abs_det_le A := hA
  have h_loc_21662 : ε = Q + δ := by simp only [δ]; abel
  rw [h_loc_21662]
  have h_le_4957 : Q = complex_linear_map_of_rational (pairing_condition_of_abs_det_le A) := by simp only [Q]; rw [hA']
  rw [h_le_4957]
  exact recursive_degree_bound_add (degree_bound_integer_matrix A) h_le_140

end finite_scale_index.E7
