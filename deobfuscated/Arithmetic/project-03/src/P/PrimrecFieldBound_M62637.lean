module
public import P.UniformIdealGrowth_M87805
public import P.IntegralConditionKappa_M88079
public import Mathlib.Computability.Primrec.Basic

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField NumberField.InfinitePlace Height Module ComplexConjugate
open w_arith.Roth_1.Subspace_1 (kappa32_1 integral_condition_kappa)

variable {L : Type} [Field L] [NumberField L]

private def finite_place_matrix_bound (w : InfinitePlace L) : ℕ :=
  (Fintype.equivFin (InfinitePlace L) w : ℕ)

open Classical in
private def infinite_place_parameter (R : ℝ) (w : InfinitePlace L) : ℂ :=
  (R : ℂ) * ((finite_place_matrix_bound w : ℂ) + if w.IsReal then 0 else Complex.I)

open Classical in
private def embedding_parameter (R : ℝ) (φ : L →+* ℂ) : ℂ :=
  if (mk φ).embedding = φ then infinite_place_parameter R (mk φ) else conj (infinite_place_parameter R (mk φ))

private lemma place_bound_add_one_le_finrank (w : InfinitePlace L) :
    (finite_place_matrix_bound w : ℝ) + 1 ≤ finrank ℚ L := by
  have h1 : finite_place_matrix_bound w < Fintype.card (InfinitePlace L) := (Fintype.equivFin _ w).isLt
  have h2 : Fintype.card (InfinitePlace L) ≤ Fintype.card (L →+* ℂ) :=
    Fintype.card_le_of_surjective _ fun w => ⟨w.embedding, mk_embedding w⟩
  rw [Embeddings.card L ℂ] at h2
  exact_mod_cast (Nat.succ_le_of_lt (lt_of_lt_of_le h1 h2))

private lemma infinite_place_parameter_re (R : ℝ) (w : InfinitePlace L) :
    (infinite_place_parameter R w).re = R * finite_place_matrix_bound w := by
  unfold infinite_place_parameter
  split_ifs <;> simp

private lemma infinite_place_parameter_im_of_real (R : ℝ) {w : InfinitePlace L} (hw : w.IsReal) :
    (infinite_place_parameter R w).im = 0 := by
  unfold infinite_place_parameter
  simp [hw]

private lemma infinite_place_parameter_im_of_not_real (R : ℝ) {w : InfinitePlace L} (hw : ¬ w.IsReal) :
    (infinite_place_parameter R w).im = R := by
  unfold infinite_place_parameter
  simp [hw]

open Classical in
private lemma norm_infinite_place_parameter_le {R : ℝ} (hR : 0 ≤ R) (w : InfinitePlace L) :
    ‖infinite_place_parameter R w‖ ≤ R * finrank ℚ L := by
  have h1 : ‖(finite_place_matrix_bound w : ℂ) + (if w.IsReal then 0 else Complex.I)‖ ≤
      (finite_place_matrix_bound w : ℝ) + 1 := by
    refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp
  unfold infinite_place_parameter
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (h1.trans (place_bound_add_one_le_finrank w)) hR

private lemma embedding_parameter_re (R : ℝ) (φ : L →+* ℂ) :
    (embedding_parameter R φ).re = R * finite_place_matrix_bound (mk φ) := by
  unfold embedding_parameter
  split_ifs <;> simp [infinite_place_parameter_re]

private lemma norm_embedding_parameter_le {R : ℝ} (hR : 0 ≤ R) (φ : L →+* ℂ) :
    ‖embedding_parameter R φ‖ ≤ R * finrank ℚ L := by
  unfold embedding_parameter
  split_ifs
  · exact norm_infinite_place_parameter_le hR _
  · rw [Complex.norm_conj]
    exact norm_infinite_place_parameter_le hR _

private lemma norm_embedding_parameter_sub_le {R ρ : ℝ} {a : L}
    (hap : ∀ w : InfinitePlace L, ‖infinite_place_parameter R w - w.embedding a‖ ≤ ρ) (φ : L →+* ℂ) :
    ‖embedding_parameter R φ - φ a‖ ≤ ρ := by
  unfold embedding_parameter
  split_ifs with he
  · have h := hap (mk φ)
    rwa [he] at h
  · have lie_bracket_eq_zero_of_ne : (mk φ).embedding = ComplexEmbedding.conjugate φ :=
      (embedding_mk_eq φ).resolve_left he
    have h := hap (mk φ)
    rw [lie_bracket_eq_zero_of_ne, ComplexEmbedding.conjugate_coe_eq] at h
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj]
    exact h

private lemma im_le_norm_sub_conj {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : z.im = R) :
    R ≤ ‖z - conj z‖ := by
  have e : (z - conj z).im = 2 * R := by
    simp [hz]
    ring
  calc R ≤ |2 * R| := by rw [abs_of_nonneg (by linarith)]; linarith
    _ = |(z - conj z).im| := by rw [e]
    _ ≤ ‖z - conj z‖ := Complex.abs_im_le_norm _

private lemma one_le_abs_sub_of_ne_nat {m m' : ℕ} (h : m ≠ m') : (1 : ℝ) ≤ |(m : ℝ) - m'| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

private lemma le_norm_embedding_parameter_sub {R : ℝ} (hR : 0 ≤ R) {φ ψ : L →+* ℂ} (hφψ : φ ≠ ψ) :
    R ≤ ‖embedding_parameter R φ - embedding_parameter R ψ‖ := by
  by_cases h : mk φ = mk ψ
  · have hc : ComplexEmbedding.conjugate φ = ψ := (mk_eq_iff.mp h).resolve_left hφψ
    have hnr : ¬ (mk φ).IsReal := by
      intro hr
      have := ComplexEmbedding.isReal_iff.mp (isReal_mk_iff.mp hr)
      exact hφψ (this.symm.trans hc)
    have has_fderiv_at_im_of_has_deriv_at := infinite_place_parameter_im_of_not_real R hnr
    unfold embedding_parameter
    rw [← h]
    rcases embedding_mk_eq φ with he | he
    · have eva_108 : (mk φ).embedding ≠ ψ := by rw [he]; exact hφψ
      simp only [he, hφψ, ↓reduceIte]
      exact im_le_norm_sub_conj hR has_fderiv_at_im_of_has_deriv_at
    · have hψ : (mk φ).embedding = ψ := he.trans hc
      have eva_108 : (mk φ).embedding ≠ φ := by rw [hψ]; exact fun e => hφψ e.symm
      simp only [hψ, Ne.symm hφψ, ↓reduceIte]
      rw [norm_sub_rev]
      exact im_le_norm_sub_conj hR has_fderiv_at_im_of_has_deriv_at
  · have hk : finite_place_matrix_bound (mk φ) ≠ finite_place_matrix_bound (mk ψ) := fun e =>
      h ((Fintype.equivFin _).injective (Fin.ext e))
    have twisted_real_part_cosine_bound : (embedding_parameter R φ - embedding_parameter R ψ).re =
        R * ((finite_place_matrix_bound (mk φ) : ℝ) - finite_place_matrix_bound (mk ψ)) := by
      rw [Complex.sub_re, embedding_parameter_re, embedding_parameter_re]
      ring
    calc R = R * 1 := (mul_one R).symm
      _ ≤ R * |(finite_place_matrix_bound (mk φ) : ℝ) - finite_place_matrix_bound (mk ψ)| :=
        mul_le_mul_of_nonneg_left (one_le_abs_sub_of_ne_nat hk) hR
      _ = |(embedding_parameter R φ - embedding_parameter R ψ).re| := by
        rw [twisted_real_part_cosine_bound, abs_mul, abs_of_nonneg hR]
      _ ≤ _ := Complex.abs_re_le_norm _

public theorem primrec_field_bound : computable_separated_generator_bounds := by
  refine ⟨fun N => kappa32_1 N + N + 3, ?_, ?_⟩
  · change Computable fun N : ℕ => 2 * N * (N + 1) + N + 3
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) Primrec.id)
      (Primrec.const 3)).to_comp
  intro N d₀ h_le_4383 L _ _ h_lt_952 H hH
  have hL : finrank ℚ L ≤ N := h_lt_952.trans h_le_4383
  have hF : (((kappa32_1 N + N + 3 : ℕ)) : ℝ) = (kappa32_1 N : ℝ) + N + 3 := by push_cast; ring
  beta_reduce at hH ⊢
  rw [hF] at hH ⊢
  set C : ℝ := (kappa32_1 N : ℝ) + N + 3 with h_loc_13171
  set n := finrank ℚ L
  set x := Real.log |(discr L : ℝ)|
  have hD : 0 ≤ x := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hnd : (n : ℝ) ≤ N := by exact_mod_cast hL
  have hcov : (kappa32_1 n : ℝ) ≤ kappa32_1 N := by
    unfold kappa32_1
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) (Nat.succ_le_succ hL)
  have h_loc_3023 : (0 : ℝ) ≤ kappa32_1 N := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have analytic_geometry : 3 ≤ C := by rw [h_loc_13171]; linarith
  have hsplit : C * (x + 1) = (kappa32_1 N : ℝ) * (x + 1) + (N + 3) * (x + 1) := by
    rw [h_loc_13171]; ring
  have h3 : (3 : ℝ) ≤ (N + 3) * (x + 1) := by nlinarith
  have hcx : (kappa32_1 n : ℝ) * (1 + x) ≤
      (kappa32_1 N : ℝ) * (x + 1) := by
    rw [add_comm 1 x]; exact mul_le_mul_of_nonneg_right hcov (by linarith)
  have h_le_447 : 3 ≤ H := by
    have := mul_nonneg h_loc_3023 (show (0 : ℝ) ≤ x + 1 by linarith)
    linarith
  set R := Real.exp H
  have hlo_118 : 0 ≤ R := (Real.exp_pos H).le
  have h_lt_205 : 0 < R / 2 := by positivity
  obtain ⟨a, ha, hap⟩ := integral_condition_kappa n L rfl
    (infinite_place_parameter R) (fun w hw => infinite_place_parameter_im_of_real R hw)
  set ρ := Real.exp ((kappa32_1 n : ℝ) * (1 + x))
  have hρ : 4 * ρ ≤ R := by
    have h_le_4077 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : 4 * ρ = Real.exp (Real.log 4 + (kappa32_1 n : ℝ) * (1 + x)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_loc_8553 := norm_embedding_parameter_sub_le hap
  have hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → R / 2 ≤ ‖φ a - ψ a‖ := by
    intro φ ψ h
    have h1 := le_norm_embedding_parameter_sub hlo_118 h
    have h2 := h_loc_8553 φ
    have h3 := h_loc_8553 ψ
    have e : embedding_parameter R φ - embedding_parameter R ψ =
        (embedding_parameter R φ - φ a) - (embedding_parameter R ψ - ψ a) + (φ a - ψ a) := by ring
    have h4 := norm_add_le ((embedding_parameter R φ - φ a) - (embedding_parameter R ψ - ψ a)) (φ a - ψ a)
    have h5 := norm_sub_le (embedding_parameter R φ - φ a) (embedding_parameter R ψ - ψ a)
    rw [← e] at h4
    linarith
  have hsize : ∀ φ : L →+* ℂ, ‖φ a‖ ≤ Real.exp (H + C) := by
    intro φ
    have h1 := norm_embedding_parameter_le hlo_118 φ
    have h2 := h_loc_8553 φ
    have h3 : ‖φ a‖ ≤ ‖embedding_parameter R φ‖ + ‖embedding_parameter R φ - φ a‖ := by
      have := norm_sub_le (embedding_parameter R φ) (embedding_parameter R φ - φ a)
      rwa [sub_sub_cancel] at this
    have h4 : (N : ℝ) + 1 ≤ Real.exp C := by have := Real.add_one_le_exp C; linarith
    have h5 : R * n ≤ R * N := mul_le_mul_of_nonneg_left hnd hlo_118
    have abv_100 : R * (N + 1) ≤ R * Real.exp C := mul_le_mul_of_nonneg_left h4 hlo_118
    rw [Real.exp_add]
    linarith
  have h_loc_23415 : ∀ φ : L →+* ℂ, Real.log ‖φ a‖ ≤ H + C := by
    intro φ
    rcases (norm_nonneg (φ a)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp hpos).mpr (hsize φ)
  have h_le_1509 : logHeight ![(1 : L), a] ≤ n * (H + C) := by
    rw [logHeight_swap, logHeight_eq_log_mulHeight, ← mulHeight₁_eq_mulHeight,
      ← logHeight₁_eq_log_mulHeight₁, NumberField.logHeight₁_eq]
    have hfin : ∑ᶠ v : FinitePlace L, (v a).posLog = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
      have height_cons_one_le_sum : 0 ≤ v a := by rw [FinitePlace.coe_apply]; exact v.1.nonneg a
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg height_cons_one_le_sum]
      have h := FinitePlace.norm_le_one (K := L) (FinitePlace.maximalIdeal v) (⟨a, ha⟩ : 𝓞 L)
      rwa [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
    rw [hfin, add_zero]
    calc ∑ w : InfinitePlace L, (w.mult : ℝ) * (w a).posLog
        ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (H + C) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          change max 0 (Real.log (w a)) ≤ H + C
          refine max_le (by linarith) ?_
          rw [← norm_embedding_eq w a]
          exact h_loc_23415 _
      _ = n * (H + C) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast sum_mult_eq
  have hprim : IntermediateField.adjoin ℚ {a} = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun y => IsAlgClosed.splits _) a).mpr ?_
    intro f g hfg
    by_contra eva_108
    have hne' : (f : L →+* ℂ) ≠ (g : L →+* ℂ) := fun e => eva_108 (AlgHom.coe_ringHom_injective e)
    have h := hsep _ _ hne'
    have hfg' : (f : L →+* ℂ) a = (g : L →+* ℂ) a := hfg
    rw [hfg', sub_self, norm_zero] at h
    linarith
  refine ⟨⟨a, ha⟩, hprim, fun φ => h_loc_23415 φ, fun φ ψ h => ?_, h_le_1509⟩
  have h := hsep φ ψ h
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc H - C ≤ H - Real.log 2 := by linarith
    _ = Real.log (R / 2) := by rw [Real.log_div (by positivity) (by norm_num), Real.log_exp]
    _ ≤ Real.log ‖φ a - ψ a‖ := Real.log_le_log h_lt_205 h

end w_arith.AbelianHeights_1
