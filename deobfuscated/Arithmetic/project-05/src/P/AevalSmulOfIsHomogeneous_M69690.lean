module
public import P.AevalSmulOfIsHomogeneous_M05165
public import P.SelectedMonomialTransformIsHomogeneous_M52767
public import P.AevalSmulOfIsHomogeneous_M08859
public import P.LogHeightRatioLe_M99550
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial Module w_arith.AmpleCotangent_1 w_arith.V.EffectiveForm_1

namespace subextension_bound_lift

variable {k : Type} [Field k] {r : ℕ}

private theorem aeval_smul_of_is_homogeneous {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem log_value_chart_formula {L : Type} [Field L] [Algebra k L] {M : ℕ} {c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (c l).IsHomogeneous M) (b : Fin (r + 1)) {x : Fin (r + 1) → L} (hb : x b ≠ 0)
    (h_loc_1568 : logValue_1 M c ∅ b x x = 0) (y : Fin (r + 1) → L) :
    logValue_1 M c ∅ b x y =
      ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) := by
  have hx : x = x b • fun j => x j / x b := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have exi_115 : ∀ l, aeval x (c l) = x b ^ M * aeval (fun j => x j / x b) (c l) := fun l => by
    conv_lhs => rw [hx]
    exact aeval_smul_of_is_homogeneous (hc l) _ _
  simp only [logValue_1, Finset.notMem_empty, if_false, mul_one] at h_loc_1568 ⊢
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero _ hb)] at h_loc_1568
  simp only [exi_115] at h_loc_1568 ⊢
  have h_loc_7723 : ∑ l, aeval (fun j => x j / x b) (c l) * x l = 0 := by
    have : ∑ l, x b ^ M * aeval (fun j => x j / x b) (c l) * x l =
        x b ^ M * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
      rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ hb)] at h_loc_1568
    exact h_loc_1568
  have hsplit : ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) =
      (∑ l, aeval (fun j => x j / x b) (c l) * y l) / x b -
        y b / x b ^ 2 * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hsplit, h_loc_7723, mul_zero, sub_zero, Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

private theorem tangent_normalize {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous_1 ρ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (r + 1) → L} (h : Tangent_1 ρ x y) {b : Fin (r + 1)} (hb : x b ≠ 0) :
    Tangent_1 ρ (fun j => x j / x b) (fun l => (y l * x b - x l * y b) / x b ^ 2) := by
  obtain ⟨hx0, hx⟩ := h
  have hsx : (fun j => x j / x b) = (x b)⁻¹ • x := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  refine ⟨fun h0 => hb ?_, fun i => ?_⟩
  · have := congrFun h0 b
    simpa [hb] using this
  obtain ⟨e, he⟩ := hρ i
  have h_loc_7119 : ∑ l, x l * aeval x (pderiv l (ρ i)) = e * aeval x (ρ i) := by
    have := congrArg (aeval x) he.sum_X_mul_pderiv
    simpa [map_sum, nsmul_eq_mul] using this
  refine ⟨?_, ?_⟩
  · rw [hsx, aeval_smul_of_is_homogeneous he, (hx i).1, mul_zero]
  · have hd : ∀ l, (pderiv l (ρ i)).IsHomogeneous (e - 1) := fun l => he.pderiv (i := l)
    have hs : ∀ l, aeval (fun j => x j / x b) (pderiv l (ρ i)) = (x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i)) :=
      fun l => by rw [hsx, aeval_smul_of_is_homogeneous (hd l)]
    simp only [hs]
    have h1 := (hx i).2
    have h2 : ∑ l, x l * aeval x (pderiv l (ρ i)) = 0 := by rw [h_loc_7119, (hx i).1, mul_zero]
    have : ∑ l, (y l * x b - x l * y b) / x b ^ 2 * ((x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i))) =
        (x b)⁻¹ ^ (e - 1) / x b * ∑ l, y l * aeval x (pderiv l (ρ i)) -
          (x b)⁻¹ ^ (e - 1) * y b / x b ^ 2 * ∑ l, x l * aeval x (pderiv l (ρ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [this, h1, h2, mul_zero, mul_zero, sub_zero]

private theorem differential_value_eq_log_value {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ) {L : Type}
    [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L} (hx : ω.projective_chart_condition_1 o x) (a : Fin ω.g) (D : L → L) :
    ω.value_1 a o x D = logValue_1 ω.M (ω.c a o) ∅ o x (fun l => D (x l)) := by
  simp [HomogeneousCoefficientSystem.value_1, logValue_1, hx.2.1]

private theorem derivation_mv_polynomial_aeval {L : Type} [Field L] [Algebra k L] (D : Derivation k L L) (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1)) k) : D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem derivation_tangent {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0) (D : Derivation k L L) :
    Tangent_1 ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← derivation_mv_polynomial_aeval, h i, map_zero]⟩⟩

end subextension_bound_lift

open subextension_bound_lift in
theorem subextension_bound_lift_holds : subextension_bound_lift := by
  intro h_arg_5368 hT G G' blo_104 h_arg_3734 h_loc_18205 h_loc_7044 S hΛ K _ _ o ζ hζ g m n θ ρ₁ law hθ hex hmn h_le_7006 h_loc_20176 h_le_6177 hls h_loc_11455
  classical
  have hG : Num_100 G := blo_104.1
  have h_le_8207 : Lift G G' := theta_locus_at.lift (i := 0) blo_104
  have hint : ∀ {L : Type} [Field L] (y : Fin (S.r + 1) → L), y ≠ 0 → Interior_1 S.ω.Λ y := fun y hy => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hy
    exact ⟨b, hΛ b, hb⟩
  have int_109 : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (ρ₁ i) = 0) → ∃ P : S.G.FieldValuedPoint S.E, P.BaseChangeCompatibility y :=
    fun y hy0 hy => HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous ((common_zero_iff_of_empty_support S hΛ h_le_7006 h_loc_20176 hy0).2 hy) (hint y hy0)
  have h_le_4623 : ∀ i, (ρ₁ i).totalDegree ≤ g := fun i => by
    obtain ⟨q, hq, he⟩ := h_le_6177 i
    rw [← he]
    exact (height_bound_of_growth_duality.total_degree_specialization_le θ q).trans hq.1
  have h_le_1473 : ∀ j l, (law j l).totalDegree ≤ g := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    exact (total_degree_specialize_le_2 θ q).trans hq.1
  obtain ⟨c, h_loc_15537, hcb⟩ := h_loc_18205 S g m n ρ₁ law hΛ h_le_7006 int_109 (fun P Q x y _ _ hP hQ => h_loc_11455 P Q x y hP hQ) hmn h_le_4623
    h_le_1473
  set A := G^[2] g with hA
  have h_mem_251 : G g + 2 ≤ A := hG.add_two_le_majorant_1 (G g)
  have hgA : g + 2 ≤ A := (hG.add_two_le_majorant_1 g).trans (hG.add_two_le_majorant_1 (G g) |>.trans' (by omega))
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have hfin : finrank ℚ S.k ≤ g := finrank_span_le_of_generic_relations hθ hex
  have h_loc_21209 : S.r ≤ g := by omega
  have hsum := exceptional_generator_bound hG h_arg_3734.2.2.2.2.2.2.1 hθ hex hmn h_le_6177 hls
  have hc1 : ∀ i b l, coeffHeight_1 (c i b l) ≤ (A : ℝ) ^ (A + 13) := fun i b l => by
    refine (hcb i b l).2.trans ?_
    calc (G g : ℝ) * _ ≤ (G g : ℝ) * (A : ℝ) ^ (A + 12) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 12) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : G g ≤ A)) (by positivity)
      _ = (A : ℝ) ^ (A + 13) := by ring
  obtain ⟨c', h_arg_5414, h_le_4026, h_arg_4076⟩ :=
    polynomial_family_height_bound c (G g) ((A : ℝ) ^ (A + 13)) (by positivity) (fun i b l => (hcb i b l).1) hc1
  set g₂ := G^[5] g with hg₂
  have matrix_differential_eq : A ≤ G^[4] g := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : A + A + 15 ≤ G^[4] g := by
    have h1 : A + A ≤ G^[3] g := hG.lev_100 (i := 2) le_rfl le_rfl
    have h2 : 15 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_majorant g) (by norm_num : 2 ≤ 3))
    exact hG.lev_100 (i := 3) h1 h2
  have ten_101 : A ^ (A + A + 15) ≤ g₂ := hG.pow_le_span_bounded_monomials (i := 4) matrix_differential_eq parabolic_lie_automorphism_exp_of_nilpotent_ad
  have h_le_6732 : A ≤ g₂ := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have h_le_3564 : ∀ i b l, coeffHeight_1 (c' i b l) ≤ g₂ := fun i b l => by
    refine (h_le_4026 i b l).trans ?_
    have rea_104 : ((S.r + 2 : ℕ) : ℝ) ≤ A := by exact_mod_cast (by omega : S.r + 2 ≤ A)
    have differential_eq : ((G g + 2 : ℕ) : ℝ) ^ (S.r + 1) ≤ (A : ℝ) ^ A :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_mem_251) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hf : (A : ℝ) ^ (A + 13) + finrank ℚ S.k ≤ (A : ℝ) ^ (A + 14) := by
      have : (finrank ℚ S.k : ℝ) ≤ (A : ℝ) ^ (A + 13) :=
        (by exact_mod_cast (by omega : finrank ℚ S.k ≤ A) : (finrank ℚ S.k : ℝ) ≤ A).trans
          (le_self_pow₀ (by linarith) (by omega))
      calc _ ≤ 2 * (A : ℝ) ^ (A + 13) := by linarith
        _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 13) := mul_le_mul_of_nonneg_right hA2 (by positivity)
        _ = _ := by ring
    calc ((S.r : ℝ) + 2) * ((G g : ℝ) + 2) ^ (S.r + 1) * ((A : ℝ) ^ (A + 13) + finrank ℚ S.k)
        ≤ (A : ℝ) * (A : ℝ) ^ A * (A : ℝ) ^ (A + 14) := by
          push_cast at rea_104 differential_eq
          gcongr
      _ = (A : ℝ) ^ (A + A + 15) := by ring
      _ ≤ g₂ := by exact_mod_cast ten_101
  have h_le_4438 : ∀ i b l, (c' i b l).totalDegree ≤ g₂ := fun i b l =>
    (h_arg_5414 i b l).totalDegree_le.trans (by omega)
  obtain ⟨N, lie_103, hN⟩ := h_loc_7044 g₂ S.k θ S.r hθ (by
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1351⟩ := hex
    exact ⟨H, h_ne_zero_173, height_bound_of_growth_duality.effective_form_bound_mono (by omega) h_loc_24104, h_mem_1351⟩) (by omega)
  have h_loc_20506 : (N : S.k) ≠ 0 := Nat.cast_ne_zero.2 lie_103
  obtain ⟨κ, μ, h_arg_4065⟩ := homogeneous_chart_polynomial_bound h_arg_5368 hT S hΛ hζ h_le_7006 h_loc_20176 h_loc_15537
  let c'' : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k :=
    fun i b l => C (N : S.k) * c' i b l
  have com_102 : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) i b, x b ≠ 0 →
      logValue_1 (G g + 1) (c'' i b) ∅ b x y = algebraMap S.k L N *
        ∑ l, aeval (fun j => x j / x b) (c i b l) * ((y l * x b - x l * y b) / x b ^ 2) := by
    intro L _ _ x y i b hb
    rw [← h_arg_4076 L x y i b hb]
    simp only [logValue_1, c'', map_mul, aeval_C, Finset.notMem_empty, if_false, mul_one]
    rw [← mul_div_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  have hν : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, Tangent_1 ρ₁ x y → x b ≠ 0 → ∀ i,
      logValue_1 (G g + 1) (c'' i b) ∅ b x y =
        ∑ a, algebraMap S.k L (N * κ i a) * logValue_1 S.ω.M (S.ω.c a b) ∅ b x y := by
    intro L _ _ x y b h hb i
    have hS := tangent_of_restriction S h_loc_20176 h
    have h_loc_1568 : ∀ a, logValue_1 S.ω.M (S.ω.c a b) ∅ b x x = 0 := fun a => by
      have := S.ω.split_coordinate_poly L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨h1, -⟩ := h_arg_4065 L _ _ b (tangent_normalize h_le_7006 h hb) (div_self hb) (by ring)
    rw [com_102 L x y i b hb, h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [log_value_chart_formula (S.ω.homogeneous a b) b hb (h_loc_1568 a) y, map_mul, map_natCast]
    ring
  have hω : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, Tangent_1 ρ₁ x y → x b ≠ 0 → ∀ a,
      logValue_1 S.ω.M (S.ω.c a b) ∅ b x y =
        ∑ i, algebraMap S.k L (μ a i / N) * logValue_1 (G g + 1) (c'' i b) ∅ b x y := by
    intro L _ _ x y b h hb a
    have hS := tangent_of_restriction S h_loc_20176 h
    have h_loc_1568 : logValue_1 S.ω.M (S.ω.c a b) ∅ b x x = 0 := by
      have := S.ω.split_coordinate_poly L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨-, h2⟩ := h_arg_4065 L _ _ b (tangent_normalize h_le_7006 h hb) (div_self hb) (by ring)
    rw [log_value_chart_formula (S.ω.homogeneous a b) b hb h_loc_1568 y, h2 a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [com_102 L x y i b hb, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ h_loc_20506]
  let ω₁ : HomogeneousCoefficientSystem ρ₁ :=
    { M := G g + 1
      g := S.r + 1
      c := c''
      Λ := fun _ => ∅
      homogeneous := fun a b l => (h_arg_5414 a b l).C_mul _
      unit := fun _ _ _ _ _ _ _ _ l hl => absurd hl (Finset.notMem_empty l)
      split_coordinate_poly := fun L _ _ x _ _ a b hb => by
        show logValue_1 (G g + 1) (c'' a b) ∅ b x x = 0
        rw [com_102 L x x a b hb]
        simp
      glue := fun L _ _ x y h _ a b b' hb hb' => by
        show logValue_1 (G g + 1) (c'' a b) ∅ b x y = logValue_1 (G g + 1) (c'' a b') ∅ b' x y
        rw [hν L x y b h hb a, hν L x y b' h hb' a]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have hS := tangent_of_restriction S h_loc_20176 h
        have := S.ω.glue L x y hS (hint x hS.1) a' b b' hb hb'
        rw [hΛ b, hΛ b'] at this
        rw [this] }
  have h_loc_84 : ∀ {L : Type} [Field L] [Algebra S.k L] {o' : Fin (S.r + 1)} {x : Fin (S.r + 1) → L},
      ω₁.projective_chart_condition_1 o' x → S.ω.projective_chart_condition_1 o' x ∧ x ≠ 0 := fun {L} _ _ {o'} {x} hx => by
    have hx0 : x ≠ 0 := fun h0 => by simpa [h0] using hx.2.1
    exact ⟨⟨hΛ o', hx.2.1, (common_zero_iff_of_empty_support S hΛ h_le_7006 h_loc_20176 hx0).2 hx.2.2⟩, hx0⟩
  have h_loc_302 : ∀ (L : Type) [Field L] [Algebra S.k L] (o' : Fin (S.r + 1)) (x : Fin (S.r + 1) → L),
      ω₁.projective_chart_condition_1 o' x → ∀ D : Derivation S.k L L,
      (∀ i, ω₁.value_1 i o' x D = ∑ a, algebraMap S.k L (N * κ i a) * S.ω.value_1 a o' x D) ∧
      ∀ a, S.ω.value_1 a o' x D = ∑ i, algebraMap S.k L (μ a i / N) * ω₁.value_1 i o' x D := by
    intro L _ _ o' x hx D
    obtain ⟨hxS, hx0⟩ := h_loc_84 hx
    have ht := derivation_tangent hx0 hx.2.2 D
    have hb : x o' ≠ 0 := by rw [hx.2.1]; exact one_ne_zero
    refine ⟨fun i => ?_, fun a => ?_⟩
    · rw [differential_value_eq_log_value ω₁ hx, hν L x _ o' ht hb i]
      simp only [differential_value_eq_log_value S.ω hxS]
    · rw [differential_value_eq_log_value S.ω hxS, hω L x _ o' ht hb a]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun t => algebraMap S.k L (μ a i / N) * t) (differential_value_eq_log_value ω₁ hx i D).symm
  have hlo_136 : ω₁.IntegralSubsetMonomials := fun L _ _ o' x hx D hD l =>
    S.spanning L o' x (h_loc_84 hx).1 D (fun a => by rw [(h_loc_302 L o' x hx D).2 a]; simp [hD]) l
  have hclosed : ω₁.Closed_1 := fun L _ _ o' x hx i D D' => by
    have aeval_smul_of_homogeneous_2 : ∀ (E : Derivation S.k L L) (u : S.k) (t : L), E (algebraMap S.k L u * t) = algebraMap S.k L u * E t :=
      fun E u t => by rw [← Algebra.smul_def, E.map_smul, Algebra.smul_def]
    rw [(h_loc_302 L o' x hx D').1 i, (h_loc_302 L o' x hx D).1 i, (h_loc_302 L o' x hx ⁅D, D'⁆).1 i, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_smul_of_homogeneous_2, aeval_smul_of_homogeneous_2, ← mul_sub, S.closed L o' x (h_loc_84 hx).1 a D D']
  obtain ⟨G₁, e, h_arg_8243, he⟩ := homogeneous_empty_support_case S hΛ h_le_7006 h_loc_20176 law h_loc_11455 ω₁ (fun _ => rfl) (fun a a' => N * κ a a')
    (fun L _ _ o' x hx a D => (h_loc_302 L o' x hx D).1 a)
  have hgen : ω₁.normalized_at o ζ := by
    obtain ⟨⟨-, h_loc_7612, h_loc_23731⟩, hadj, commuting_matrix_polynomial_relation⟩ := hζ
    have prime_measure_eq_1 : ζ ≠ 0 := fun h0 => by simp [h0] at h_loc_7612
    refine ⟨⟨rfl, h_loc_7612, (common_zero_iff_of_empty_support S hΛ h_le_7006 h_loc_20176 prime_measure_eq_1).1 h_loc_23731⟩, hadj, fun L _ _ P q m' hq tan_101 => ?_⟩
    exact commuting_matrix_polynomial_relation L ⟨P.1, (common_zero_iff_of_empty_support S hΛ h_le_7006 h_loc_20176 P.1.rep_nonzero).2 P.2.1, hint _ P.1.rep_nonzero⟩ q m' hq tan_101
  have h_le_7478 : ∀ {x : ℕ}, x ≤ A → x ≤ G' g := fun hx => h_le_8207.le (i := 2) hx (by norm_num)
  refine ⟨ω₁, G₁, e, hlo_136, hclosed, fun _ => rfl, ⟨hθ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hgen, he⟩
  · obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1351⟩ := hex
    exact ⟨H, h_ne_zero_173, height_bound_of_growth_duality.effective_form_bound_mono (h_le_7478 (by omega)) h_loc_24104, h_mem_1351⟩
  · simpa using h_le_7478 (by omega)
  · exact h_le_7478 (by omega)
  · exact h_le_7478 (x := G g + 1) (by omega)
  · exact h_le_7478 (x := S.r + 1) (by omega)
  · intro i
    obtain ⟨q, hq, he⟩ := h_le_6177 i
    exact ⟨q, height_bound_of_growth_duality.effective_form_bound_mono (h_le_7478 (by omega)) hq, he⟩
  · intro a b l
    obtain ⟨q, hq, he⟩ := hN (c' a b l) (h_le_4438 a b l) (h_le_3564 a b l)
    exact ⟨q, height_bound_of_growth_duality.effective_form_bound_mono (h_le_8207.le (i := 6) le_rfl (by norm_num)) hq, he⟩
  · exact h_arg_8243 (fun P => ∃ q, Bounded_1 g q ∧ aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = P) hls

end Corollaries_1.LogCotangent_1
