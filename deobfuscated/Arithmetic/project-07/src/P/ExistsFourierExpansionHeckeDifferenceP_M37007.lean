module

public import P.MemHeckeRepresentativesIff_M82155
public import P.QParameterIdentity_M26652
public import P.HasFourierExpansion_M21290
import P.NatDegreeUpperHalfPlanePolynomial_M28899
import P.TenVariableDegreeInduction_M52973

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

variable {l : ℕ}

private lemma expansion_iff_has_sum {N a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ} :
    has_fourier_expansion_1 N a c f ↔ ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam N τ ^ n)
      (Function.Periodic.qParam N τ ^ a * f τ) := by
  simp only [has_fourier_expansion_1, Algebra.algebraMap_self, RingHom.id_apply]

private lemma fourier_expansion_summable_norm {N a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hN : 0 < N) (h : has_fourier_expansion_1 N a c f) (τ : ℍ) :
    Summable fun n ↦ ‖c n * Function.Periodic.qParam N τ ^ n‖ := by
  rw [expansion_iff_has_sum] at h
  let σ : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  set w := Function.Periodic.qParam N σ
  set z := Function.Periodic.qParam N τ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hzw : ‖z‖ < ‖w‖ := by
    simp only [z, w, Function.Periodic.norm_qParam, Real.exp_lt_exp]
    have hσ : (σ : ℂ).im = τ.im / 2 := by simp [σ]
    rw [hσ, coe_im]
    have := τ.im_pos
    apply div_lt_div_of_pos_right _ hN'
    nlinarith [Real.pi_pos]
  obtain ⟨C, hC⟩ := exists_norm_le_of_cauchySeq (h σ).tendsto_sum_nat.cauchySeq
  have hw : 0 < ‖w‖ := (norm_nonneg z).trans_lt hzw
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hw).mpr hzw)).mul_left C)
  calc ‖c n * z ^ n‖ = ‖c n * w ^ n‖ * (‖z‖ / ‖w‖) ^ n := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow]
        field_simp
    _ ≤ C * (‖z‖ / ‖w‖) ^ n := by gcongr; exact hC n

private lemma fourier_expansion_shift {N a b : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : has_fourier_expansion_1 N a c f) (hab : a ≤ b) :
    has_fourier_expansion_1 N b (fun n ↦ if b - a ≤ n then c (n - (b - a)) else 0) f := by
  rw [expansion_iff_has_sum] at h ⊢
  intro τ
  set z := Function.Periodic.qParam N τ
  refine ((add_left_injective (b - a)).hasSum_iff fun n hn ↦ ?_).mp ?_
  · have hn' : n < b - a := by
      by_contra hnk
      exact hn ⟨n - (b - a), by simp only; omega⟩
    simp [show ¬b - a ≤ n by omega]
  · have hb : b = (b - a) + a := by omega
    convert (h τ).mul_left (z ^ (b - a)) using 1
    · ext n
      simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ite_true,
        Nat.add_sub_cancel, pow_add]
      ring
    · rw [hb, pow_add, Nat.add_sub_cancel]
      ring

private lemma fourier_expansion_sub {N a : ℕ} {c d : ℕ → ℂ} {f g : ℍ → ℂ}
    (hf : has_fourier_expansion_1 N a c f) (hg : has_fourier_expansion_1 N a d g) :
    has_fourier_expansion_1 N a (fun n ↦ c n - d n) fun τ ↦ f τ - g τ := by
  rw [expansion_iff_has_sum] at hf hg ⊢
  intro τ
  convert (hf τ).sub (hg τ) using 1
  · ext n
    ring
  · ring

private lemma fourier_expansion_mul_1 {N a b : ℕ} {c d : ℕ → ℂ} {f g : ℍ → ℂ} (hN : 0 < N)
    (hf : has_fourier_expansion_1 N a c f) (hg : has_fourier_expansion_1 N b d g) :
    has_fourier_expansion_1 N (a + b) (fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2)
      fun τ ↦ f τ * g τ := by
  have sf := fourier_expansion_summable_norm hN hf
  have sg := fourier_expansion_summable_norm hN hg
  rw [expansion_iff_has_sum] at hf hg ⊢
  intro τ
  have h_loc_5817 := sf τ
  have h_loc_9218 := sg τ
  set z := Function.Periodic.qParam N τ
  have h_loc_5629 : ∀ n, ∑ p ∈ Finset.antidiagonal n, c p.1 * z ^ p.1 * (d p.2 * z ^ p.2) =
      (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
  have key : Summable fun n ↦ ‖(∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n‖ := by
    simpa only [h_loc_5629] using summable_norm_sum_mul_antidiagonal_of_summable_norm h_loc_5817 h_loc_9218
  have e : (z ^ a * f τ) * (z ^ b * g τ) =
      ∑' n, (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n := by
    rw [← (hf τ).tsum_eq, ← (hg τ).tsum_eq]
    simpa only [h_loc_5629] using tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h_loc_5817 h_loc_9218
  convert key.of_norm.hasSum using 1
  rw [← e, pow_add]
  ring

private lemma fourier_expansion_one (N : ℕ) :
    has_fourier_expansion_1 N 0 (fun n ↦ if n = 0 then (1 : ℂ) else 0) fun _ ↦ 1 := by
  rw [expansion_iff_has_sum]
  intro τ
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  · ext n
    split_ifs <;> simp [*]
  · simp

private lemma exists_fourier_expansion_prod_1 {ι : Type*} {N : ℕ} (hN : 0 < N) (s : Finset ι)
    (a : ι → ℕ) (u : ι → ℂ) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, ∃ c : ℕ → ℂ, c 0 = u i ∧ has_fourier_expansion_1 N (a i) c (F i)) :
    ∃ c : ℕ → ℂ, c 0 = ∏ i ∈ s, u i ∧
      has_fourier_expansion_1 N (∑ i ∈ s, a i) c fun τ ↦ ∏ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun n ↦ if n = 0 then (1 : ℂ) else 0, by simp, by simpa using fourier_expansion_one N⟩
  | insert i s hi ih =>
    obtain ⟨c, hc0, hc⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ⟨fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2, ?_, ?_⟩
    rotate_left
    · simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using
        fourier_expansion_mul_1 hN hc hd
    · simp [Finset.prod_insert hi, hc0, has_matrix_derivative_at_ratio]

private lemma exists_inverse_fourier_expansion {N k : ℕ} (hk : 0 < k) (w : ℍ → ℍ)
    (u : ℂ) (hu : u ≠ 0)
    (hw : ∀ τ : ℍ, Function.Periodic.qParam 1 (w τ) = u * Function.Periodic.qParam N τ ^ k) :
    ∃ c : ℕ → ℂ, c 0 = u⁻¹ ∧ has_fourier_expansion_1 N k c fun τ ↦ upper_half_plane_value_2 (w τ) := by
  obtain ⟨e, he0, -, he⟩ := q_parameter_identity
  refine ⟨fun n ↦ if k ∣ n then u⁻¹ * ((e (n / k) : ℂ) * u ^ (n / k)) else 0, by simp [he0], ?_⟩
  rw [expansion_iff_has_sum]
  intro τ
  set z := Function.Periodic.qParam N τ
  refine ((mul_right_injective₀ hk.ne').hasSum_iff fun n hn ↦ ?_).mp ?_
  · have : ¬k ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [this]
  · have := (he (w τ)).mul_left u⁻¹
    rw [hw τ] at this
    convert this using 1
    · ext n
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left n hk]
      rw [mul_pow, ← pow_mul]
      ring
    · rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

private lemma q_param_one_eq_pow (hl : l ≠ 0) (z : ℂ) :
    Function.Periodic.qParam 1 z = Function.Periodic.qParam l z ^ l := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma q_param_mul_level (hl : l ≠ 0) (z : ℂ) :
    Function.Periodic.qParam 1 (l * z) = Function.Periodic.qParam l z ^ (l * l) := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma q_param_shift_div_level (hl : l ≠ 0) (b : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((z + b) / l) =
      Function.Periodic.qParam l b * Function.Periodic.qParam l z ^ 1 := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, pow_one, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma hecke_action_dilation (hl : 0 < l) (τ : ℍ) :
    (hecke_action (l, 0, 1) τ : ℂ) = l * τ := by
  have h : ((l : ℂ) * τ + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ) = l * τ := by simp
  have has_fderiv_at_im_of_has_deriv_at : 0 < ((l : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hl : (0 : ℝ) < l) τ.im_pos
  simp only [hecke_action]
  rw [h, ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]

private lemma hecke_action_translation_div (hl : 0 < l) (b : ℕ) (τ : ℍ) :
    (hecke_action (1, b, l) τ : ℂ) = (τ + b) / l := by
  have h : (((1 : ℕ) : ℂ) * τ + (b : ℂ)) / (l : ℂ) = (τ + b) / l := by simp
  have has_fderiv_at_im_of_has_deriv_at : 0 < (((τ : ℂ) + b) / l).im := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have hτ := τ.im_pos
    simp only [Complex.div_natCast_im, Complex.add_im, coe_im, Complex.natCast_im, add_zero]
    positivity
  simp only [hecke_action]
  rw [h, ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]

private lemma hecke_representatives_prime (hl : l.Prime) :
    hecke_representatives l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
  ext ⟨a, b, d⟩
  simp only [hecke_representatives, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a', d', ⟨eventually_det_norm_controls_sum, -⟩, x, hx, rfl, rfl, rfl⟩
    rcases hl.eq_one_or_self_of_dvd a' ⟨d', eventually_det_norm_controls_sum.symm⟩ with rfl | rfl
    · exact Or.inr ⟨x, by omega, rfl, rfl, by omega⟩
    · have : d' = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (eventually_det_norm_controls_sum.trans (mul_one a').symm)
      subst this
      exact Or.inl ⟨rfl, by omega, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨x, hx, rfl, rfl, rfl⟩)
    · exact ⟨_, _, ⟨mul_one _, hl.ne_zero⟩, 0, one_pos, rfl, rfl, rfl⟩
    · exact ⟨_, _, ⟨one_mul _, hl.ne_zero⟩, x, hx, rfl, rfl, rfl⟩

private lemma fourier_expansion_hecke_dilation_difference (hl : 1 < l) :
    ∃ c : ℕ → ℂ, c 0 = -1 ∧ has_fourier_expansion_1 l (l * l) c
      fun τ ↦ upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action (l, 0, 1) τ) := by
  have hlo_200 : 0 < l := by omega
  obtain ⟨c, -, hc⟩ := exists_inverse_fourier_expansion (N := l) hlo_200 (fun τ ↦ τ) 1
    one_ne_zero fun τ ↦ by rw [one_mul, q_param_one_eq_pow hlo_200.ne']
  obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := exists_inverse_fourier_expansion (N := l) (k := l * l)
    (Nat.mul_pos hlo_200 hlo_200) (hecke_action (l, 0, 1)) 1 one_ne_zero fun τ ↦ by
      rw [one_mul, hecke_action_dilation hlo_200, q_param_mul_level hlo_200.ne']
  have hlt : l < l * l := Nat.lt_mul_self_iff.mpr hl
  refine ⟨_, ?_, fourier_expansion_sub (fourier_expansion_shift hc (Nat.le_mul_self l)) hd⟩
  simp [Nat.sub_ne_zero_of_lt hlt, has_matrix_derivative_at_ratio]

private lemma fourier_expansion_hecke_shift_difference (hl : 1 < l) (b : ℕ) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ has_fourier_expansion_1 l l c
      fun τ ↦ upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action (1, b, l) τ) := by
  have hlo_200 : 0 < l := by omega
  obtain ⟨c, hc0, hc⟩ := exists_inverse_fourier_expansion (N := l) hlo_200 (fun τ ↦ τ) 1
    one_ne_zero fun τ ↦ by rw [one_mul, q_param_one_eq_pow hlo_200.ne']
  obtain ⟨d, -, hd⟩ := exists_inverse_fourier_expansion (N := l) (k := 1) one_pos
    (hecke_action (1, b, l)) _ (Function.Periodic.qParam_ne_zero _) fun τ ↦ by
      rw [hecke_action_translation_div hlo_200, q_param_shift_div_level hlo_200.ne']
  refine ⟨_, ?_, fourier_expansion_sub hc (fourier_expansion_shift hd hlo_200)⟩
  simp [show l - 1 ≠ 0 by omega, hc0]

theorem exists_fourier_expansion_hecke_difference_prod (hl : l.Prime) :
    ∃ c : ℕ → ℂ, c 0 = -1 ∧ has_fourier_expansion_1 1 (2 * l) c
      fun τ ↦ ∏ x ∈ hecke_representatives l, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ)) := by
  have hlo_200 : 0 < l := hl.pos
  have level_ne_one : 1 < l := hl.one_lt
  set F : ℍ → ℂ := fun τ ↦ ∏ x ∈ hecke_representatives l, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action x τ))
  obtain ⟨e, he0, he⟩ : ∃ e : ℕ → ℂ, e 0 = -1 ∧ has_fourier_expansion_1 l (l * (2 * l)) e F := by
    have hnot : (l, 0, 1) ∉ (Finset.range l).image fun b ↦ (1, b, l) := by
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq, not_exists, not_and]
      intro b _ h
      omega
    have hinj : Function.Injective fun b : ℕ ↦ (1, b, l) := fun b b' h ↦ by
      simpa using h
    have hF : F = fun τ ↦ (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action (l, 0, 1) τ)) *
        ∏ b ∈ Finset.range l, (upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action (1, b, l) τ)) := by
      ext τ
      simp only [F, hecke_representatives_prime hl, Finset.prod_insert hnot, Finset.prod_image
        fun b _ b' _ h ↦ hinj h]
    obtain ⟨c, hc0, hc⟩ := fourier_expansion_hecke_dilation_difference level_ne_one
    obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := exists_fourier_expansion_prod_1 hlo_200 (Finset.range l) (fun _ ↦ l)
      (fun _ ↦ 1) (fun b τ ↦ upper_half_plane_value_2 τ - upper_half_plane_value_2 (hecke_action (1, b, l) τ))
      fun b _ ↦ fourier_expansion_hecke_shift_difference level_ne_one b
    have h_loc_23654 : l * l + ∑ _b ∈ Finset.range l, l = l * (2 * l) := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [hF, ← h_loc_23654]
    refine ⟨_, ?_, fourier_expansion_mul_1 hlo_200 hc hd⟩
    simp [hc0, has_matrix_derivative_at_ratio]
  have hT : ∀ τ, F (ModularGroup.T • τ) = F τ := by
    have hP : ∀ τ, F τ = (upper_half_plane_polynomial l τ).eval (upper_half_plane_value_2 τ) := fun τ ↦ by
      simp [F, upper_half_plane_polynomial, Polynomial.eval_prod]
    intro τ
    rw [hP, hP, upper_half_plane_polynomial_invariant, modular_value_smul]
  have hq := he.ten_variable_degree_induction hlo_200 hT
  rw [Nat.mul_div_cancel_left _ hlo_200] at hq
  exact ⟨_, by simp [he0], hq⟩

end PolynomialMinor
