import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace number_field_descent_condition_holds_2

open Polynomial

variable {L E : Type} [Field L] [Field E] [Algebra L E]

theorem aeval_mem_of_integral_coeffs (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) {s : E}
    (hs : s ∈ D) (f : L[X]) : aeval s f ∈ D := by
  induction f using Polynomial.induction_on with
  | C a => simpa using hL a
  | add p q hp hq => simpa using D.add_mem _ _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact D.mul_mem _ _ h hs

theorem valuation_at_sixth_root [CharZero L] (s : E) (hs : Transcendental L s)
    (hE : ∀ x : E, ∃ r q : L[X], x = aeval s r / aeval s q)
    (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) (h_loc_15195 : s ∈ D)
    (hT : D.valuation (s ^ 6 - 1) < 1) : valuation_subring_set_parameter_condition D (s ^ 6 - 1) := by
  have exi_115 : ∀ f : L[X], f ≠ 0 → aeval s f ≠ 0 := fun f hf h0 => hs ⟨f, hf, h0⟩
  have hle : ∀ f : L[X], D.valuation (aeval s f) ≤ 1 :=
    fun f => (D.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs D hL h_loc_15195 f)
  set T : L[X] := X ^ 6 - C 1 with h_arg_14208
  have hTs : aeval s T = s ^ 6 - 1 := by simp [h_arg_14208]
  have adj_101 : T ≠ 0 := fun h => exi_115 _ (X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1)
    (by rw [← h_arg_14208, h, map_zero])
  rw [← hTs] at hT ⊢
  obtain ⟨P, hirr, h_le_7061, hP⟩ : ∃ P : L[X], Irreducible P ∧ P ∣ T ∧ D.valuation (aeval s P) < 1 := by
    refine WfDvdMonoid.induction_on_irreducible (motive := fun a : L[X] => a ≠ 0 →
      D.valuation (aeval s a) < 1 → ∃ P : L[X], Irreducible P ∧ P ∣ a ∧
        D.valuation (aeval s P) < 1) T (fun h => absurd rfl h) ?_ ?_ adj_101 hT
    · intro u hu _ hlt
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 : D.valuation (aeval s u) * D.valuation (aeval s w) = 1 := by
        rw [← map_mul, ← map_mul, hw, map_one, map_one]
      exfalso
      have := mul_le_of_le_one_right (zero_le (a := D.valuation (aeval s u))) (hle w)
      rw [h1] at this
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
    · intro a i ha hi ih _ hlt
      by_cases hiv : D.valuation (aeval s i) < 1
      · exact ⟨i, hi, dvd_mul_right i a, hiv⟩
      · have h1 : D.valuation (aeval s i) = 1 := le_antisymm (hle i) (not_lt.1 hiv)
        rw [map_mul, map_mul, h1, one_mul] at hlt
        obtain ⟨P, hP1, hP2, h_loc_4302⟩ := ih ha hlt
        exact ⟨P, hP1, dvd_mul_of_dvd_right hP2 i, h_loc_4302⟩
  have height_ratio_le : ∀ f : L[X], D.valuation (aeval s f) < 1 → P ∣ f := by
    intro f hf
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    have h1 : D.valuation (aeval s (a * P + b * f)) < 1 := by
      rw [map_add]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle a)) hP
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle b)) hf
    rw [hab, map_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨Q, hQ⟩ := h_le_7061
  have hsq : Squarefree T :=
    (separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
  have h_loc_18077 : D.valuation (aeval s Q) = 1 := by
    refine le_antisymm (hle Q) (not_lt.1 fun hlt => hirr.not_isUnit (hsq P ?_))
    obtain ⟨R, hR⟩ := height_ratio_le Q hlt
    exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
  set γ := D.valuation (aeval s P) with hγ
  have h_loc_17067 : D.valuation (aeval s T) = γ := by rw [hQ, map_mul, map_mul, h_loc_18077, mul_one]
  have h_ne_zero_669 : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (exi_115 P hirr.ne_zero))
  have hfac : ∀ f : L[X], f ≠ 0 → ∃ k : ℕ, D.valuation (aeval s f) = γ ^ k := by
    intro f hf
    obtain ⟨k, f', hnd, rfl⟩ := WfDvdMonoid.max_power_factor hf hirr
    refine ⟨k, ?_⟩
    have h1 : D.valuation (aeval s f') = 1 :=
      le_antisymm (hle f') (not_lt.1 fun hlt => hnd (height_ratio_le f' hlt))
    rw [map_mul, map_mul, h1, mul_one, map_pow, map_pow]
  refine ⟨exi_115 T adj_101, fun x => ⟨fun hx => ?_, fun hx => lt_of_le_of_lt hx hT⟩⟩
  rw [h_loc_17067]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact zero_le
  obtain ⟨r, q, hrq⟩ := hE x
  have hq : q ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, div_zero])
  have hr : r ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, zero_div])
  have hmul : x * aeval s q = aeval s r := by rw [hrq, div_mul_cancel₀ _ (exi_115 q hq)]
  obtain ⟨exists_bounded_integer_kernel_generators, h_le_3296⟩ := hfac r hr
  obtain ⟨triple_iterate_le_of_ack_bound, h_le_5788⟩ := hfac q hq
  have com_102 : D.valuation x * γ ^ triple_iterate_le_of_ack_bound = γ ^ exists_bounded_integer_kernel_generators := by rw [← h_le_5788, ← h_le_3296, ← map_mul, hmul]
  have h_loc_14981 : γ < 1 := hP
  have hpos : 0 < γ ^ triple_iterate_le_of_ack_bound := pow_pos h_ne_zero_669 triple_iterate_le_of_ack_bound
  have hk : triple_iterate_le_of_ack_bound + 1 ≤ exists_bounded_integer_kernel_generators := by
    by_contra hlt
    have h1 : γ ^ triple_iterate_le_of_ack_bound ≤ γ ^ exists_bounded_integer_kernel_generators :=
      (pow_le_pow_iff_right_of_lt_one₀ h_ne_zero_669 h_loc_14981).2 (by omega)
    have h2 : γ ^ exists_bounded_integer_kernel_generators < 1 * γ ^ triple_iterate_le_of_ack_bound := by
      rw [← com_102]
      exact (mul_lt_mul_iff_left₀ hpos).2 hx
    rw [one_mul] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have h3 : γ ^ exists_bounded_integer_kernel_generators ≤ γ ^ (triple_iterate_le_of_ack_bound + 1) := (pow_le_pow_iff_right_of_lt_one₀ h_ne_zero_669 h_loc_14981).2 hk
  rw [← com_102, pow_succ, mul_comm (γ ^ triple_iterate_le_of_ack_bound) γ] at h3
  exact (mul_le_mul_iff_left₀ hpos).1 h3


theorem exists_lift_of_reduction {D : ValuationSubring E} {c z : E} (hc : c ∈ D) (hz : z ∈ D) :
    IsRegularOn_1 L 1 2 (D : Set E)
      (c • (PiTensorProduct.tprod E fun _ : Fin 2 => wedgeD_1 L 1 ![z] : PluriForm_1 L E 1 2)) :=
  ⟨1, fun _ => c, fun _ _ => ![z], fun _ => hc, fun _ _ j => by fin_cases j; exact hz, by simp⟩

theorem coeff_zero_mem_weight_filtration {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ ^ 2 * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp

theorem sixth_power_inverse_identity {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    t * (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp


variable (L) in
def gram_form_eq_quadratic_of_sum (s : E) : PluriForm_1 L E 1 2 := PiTensorProduct.tprod E fun _ : Fin 2 => wedgeD_1 L 1 ![s]

def coeff (s : E) : Fin 2 → E := ![(s ^ 6 - 1)⁻¹, s * (s ^ 6 - 1)⁻¹]

theorem regular_scaled_form_at_sixth_root {D : ValuationSubring E} {s : E} (hs : s ∈ D) (adj_101 : s ^ 6 - 1 ≠ 0)
    (i : Fin 2) : IsRegularOn_1 L 1 2 (D : Set E) ((s ^ 6 - 1) ^ 1 • (coeff s i • gram_form_eq_quadratic_of_sum L s)) := by
  have hmem : (s ^ 6 - 1) ^ 1 * coeff s i ∈ D := by
    fin_cases i
    · simp [coeff, mul_inv_cancel₀ adj_101]
    · have : (s ^ 6 - 1) * (s * (s ^ 6 - 1)⁻¹) = s := by field_simp
      simpa [coeff, this] using hs
  rw [smul_smul]
  exact exists_lift_of_reduction hmem hs

theorem regular_unscaled_form {D : ValuationSubring E} {s π : E} (hs : s ∈ D) (h_loc_21124 : (s ^ 6 - 1)⁻¹ ∈ D)
    (i : Fin 2) : IsRegularOn_1 L 1 2 (D : Set E) (π ^ 0 • (coeff s i • gram_form_eq_quadratic_of_sum L s)) := by
  have hmem : π ^ 0 * coeff s i ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · simpa [coeff] using h_loc_21124
    · simpa [coeff] using mul_mem hs h_loc_21124
  rw [smul_smul]
  exact exists_lift_of_reduction hmem hs

theorem form_eq_fourth_power_smul_inv (s : E) : gram_form_eq_quadratic_of_sum L s = s ^ 4 • gram_form_eq_quadratic_of_sum L s⁻¹ := by
  have hd : KaehlerDifferential.D L E s = (-s ^ 2) • KaehlerDifferential.D L E s⁻¹ := by
    have := Derivation.leibniz_inv (KaehlerDifferential.D L E) s⁻¹
    simpa only [inv_inv] using this
  have h_exists_77 : wedgeD_1 L 1 ![s] = (-s ^ 2) • wedgeD_1 L 1 ![s⁻¹] := by
    have hf : (fun i : Fin 1 => KaehlerDifferential.D L E (![s] i)) =
        fun i => (fun _ => -s ^ 2) i • KaehlerDifferential.D L E (![s⁻¹] i) := by
      funext i
      fin_cases i
      exact hd
    unfold wedgeD_1
    rw [hf, AlternatingMap.map_smul_univ]
    simp
  unfold gram_form_eq_quadratic_of_sum
  rw [h_exists_77, MultilinearMap.map_smul_univ (PiTensorProduct.tprod E) (fun _ => -s ^ 2)
    (fun _ : Fin 2 => wedgeD_1 L 1 ![s⁻¹])]
  congr 1
  simp
  ring

theorem regular_unscaled_form_at_infinity {D : ValuationSubring E} {s π : E} (hs0 : s ≠ 0) (adj_101 : s ^ 6 - 1 ≠ 0)
    (hs : s⁻¹ ∈ D) (hs1 : D.valuation s⁻¹ < 1) (i : Fin 2) :
    IsRegularOn_1 L 1 2 (D : Set E) (π ^ 0 • (coeff s i • gram_form_eq_quadratic_of_sum L s)) := by
  have h1s : (1 - s⁻¹ ^ 6)⁻¹ ∈ D := by
    refine (D.valuation_le_one_iff _).1 ?_
    rw [map_inv₀, Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le hs1 (by norm_num)), inv_one]
  have hmem : π ^ 0 * coeff s i * s ^ 4 ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · have h := coeff_zero_mem_weight_filtration hs0 adj_101
      simp only [coeff, Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
      rw [h]
      exact mul_mem (pow_mem hs 2) h1s
    · have h := sixth_power_inverse_identity hs0 adj_101
      simp only [coeff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
      rw [h]
      exact mul_mem hs h1s
  rw [form_eq_fourth_power_smul_inv, smul_smul, smul_smul]
  exact exists_lift_of_reduction hmem hs

theorem effective_bound_of_prime_power_window {K : Type} [Field K] [Algebra L K] (h_le_7493 : CenteredValuation) {t : K}
    (hyp : ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) →
      O.valuation (t ^ 6 - 1) < 1 →
        ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2)
    {F : IntermediateField L K} (X : ProjectiveImageCriterion L K) (D : ValuationSubring F) {t' : F}
    (h_loc_17123 : algebraMap F K t' = t) (hU : valuation_subring_set_parameter_condition D (t' ^ 6 - 1)) :
    2 ≤ restricted_valuation_mass X 1 F D := by
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h_arg_3553 => ?_
  obtain ⟨hO, hcomap, π', u, hπ', hu, he⟩ := h_arg_3553
  have h_loc_20689 := (h_le_7493 L K X O hO).1
  have hT := hU.valuation_comparison_of_uniformizer
  have h_loc_23 : D.valuation (t' ^ 6 - 1) = D.valuation u := hU.eq hu
  rw [← hcomap] at h_loc_23 hT
  have hTK : algebraMap F K (t' ^ 6 - 1) = t ^ 6 - 1 := by
    rw [map_sub, map_pow, map_one, h_loc_17123]
  have h1 := (comap_valuation_le_iff_7 (algebraMap F K) O _ _).1 h_loc_23.le
  have h2 := (comap_valuation_le_iff_7 (algebraMap F K) O _ _).1 h_loc_23.ge
  rw [hTK] at h1 h2
  have h_loc_9731 : O.valuation (t ^ 6 - 1) < 1 := by
    have := (comap_valuation_lt_one_iff_2 (algebraMap F K) O _).1 hT
    rwa [hTK] at this
  obtain ⟨ξ, hξ, h_mem_1314⟩ := hyp O h_loc_20689 h_loc_9731
  have h_le_2291 : O.valuation ξ ≤ O.valuation π' := (hπ'.2 ξ).1 hξ
  have hpos : 0 < O.valuation π' := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ'.1)
  have com_102 : O.valuation (u : K) = O.valuation (t ^ 6 - 1) := le_antisymm h2 h1
  have hle : O.valuation π' ^ e ≤ O.valuation π' ^ 2 := by
    rw [← he, com_102]
    exact h_mem_1314.trans (pow_le_pow_left₀ zero_le h_le_2291 2)
  have h_loc_809 : 2 ≤ e := (pow_le_pow_iff_right_of_lt_one₀ hpos hπ'.valuation_comparison_of_uniformizer).1 hle
  simp only [Pi.one_apply, mul_one]
  exact_mod_cast h_loc_809

end number_field_descent_condition_holds_2

theorem number_field_descent_condition_holds_2 : number_field_descent_condition_10 := by
  intro h_loc_19796 h_le_7493 L K _ _ _ _ t ht hyp
  set E := IntermediateField.adjoin L {t} with h_loc_18443
  obtain ⟨t', h_loc_16547⟩ : ∃ t' : E, (t' : K) = t :=
    ⟨⟨t, IntermediateField.mem_adjoin_simple_self L t⟩, rfl⟩
  have h_loc_17123 : algebraMap E K t' = t := h_loc_16547
  have ht' : Transcendental L t' := by
    rw [← h_loc_17123] at ht
    exact (transcendental_algebraMap_iff (algebraMap E K).injective).1 ht
  have exc_101 : t' ≠ 0 := ht'.ne_zero
  have adj_101 : t' ^ 6 - 1 ≠ 0 := fun h => ht' ⟨Polynomial.X ^ 6 - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1, by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]; exact h⟩
  have hE : ∀ x : E, ∃ r q : Polynomial L,
      x = Polynomial.aeval t' r / Polynomial.aeval t' q := by
    intro x
    obtain ⟨r, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff L (x : K)).1 x.2
    refine ⟨r, q, (algebraMap E K).injective ?_⟩
    rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, h_loc_17123]
    exact h
  have hind : AlgebraicIndependent L ![t'] := algebraicIndependent_unique_type_iff.2 ht'
  have h_loc_21108 : ∀ (S : Subalgebra L E), t' ∈ S → ∀ f : Polynomial L, Polynomial.aeval t' f ∈ S :=
    fun S hS f => Algebra.adjoin_le (Set.singleton_subset_iff.2 hS)
      (Polynomial.aeval_mem_adjoin_singleton L t')
  have htop : IntermediateField.adjoin L (Set.range ![(1 : E), t']) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨r, q, rfl⟩ := hE y
    have hmem : t' ∈ IntermediateField.adjoin L (Set.range ![(1 : E), t']) :=
      IntermediateField.subset_adjoin L _ ⟨1, rfl⟩
    exact div_mem (h_loc_21108 _ hmem r) (h_loc_21108 _ hmem q)
  have trace_bound_of_entry_bounds : IsTranscendenceBasis L ![t'] := by
    refine (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hind).2 ⟨fun y => ?_⟩
    obtain ⟨r, q, rfl⟩ := hE y
    have h : ∀ f : Polynomial L,
        IsAlgebraic (Algebra.adjoin L (Set.range ![t'])) (Polynomial.aeval t' f) := fun f =>
      isAlgebraic_algebraMap (⟨_, h_loc_21108 _ (show t' ∈ Algebra.adjoin L (Set.range ![t']) from
        Algebra.subset_adjoin ⟨0, rfl⟩) f⟩ :
        Algebra.adjoin L (Set.range ![t']))
    rw [div_eq_mul_inv]
    exact (h r).mul (h q).inv
  obtain ⟨h1, -, h3⟩ := h_loc_19796 L E 1
  obtain ⟨Isr_100, h_loc_17076⟩ := h1 ![t'] hind
  obtain ⟨ev, exi_115⟩ := h3 2 Isr_100
  have h_loc_24231 : ev (number_field_descent_condition_holds_2.gram_form_eq_quadratic_of_sum L t') = 1 := by
    have h := exi_115 fun _ => ![t']
    refine h.trans ?_
    have hD0 : Isr_100 0 t' = 1 := by simpa using h_loc_17076 0 0
    simp [row_100, hD0]
  refine ⟨⟨⟨1, ![1, t'], rfl, by intro b; fin_cases b <;> simp [exc_101], htop⟩⟩, 1, one_pos,
    ⟨![t'], trace_bound_of_entry_bounds⟩, fun X Y _ _ _ =>
      ⟨2, fun i => number_field_descent_condition_holds_2.coeff t' i • number_field_descent_condition_holds_2.gram_form_eq_quadratic_of_sum L t',
      ⟨?_, ![t'], hind, ?_⟩, ?_⟩⟩
  · intro h
    have := congrArg ev h
    rw [map_smul, h_loc_24231, map_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero adj_101 (by simpa [number_field_descent_condition_holds_2.coeff] using this)
  · intro i
    have hc1 : number_field_descent_condition_holds_2.coeff t' (Fin.succ 0) = ![t'] 0 * number_field_descent_condition_holds_2.coeff t' 0 := by
      simp [number_field_descent_condition_holds_2.coeff]
    rw [Fin.fin_one_eq_zero i]
    beta_reduce
    rw [smul_smul, hc1]
  intro i D hD
  beta_reduce
  obtain ⟨h_le_986, π, hπ⟩ := h_le_7493 L E Y D hD
  have hμ1 : 1 ≤ restricted_valuation_mass X 1 E D := one_le_induced_valuation_weight (fun _ => le_rfl) E D
  have h_loc_21264 : ((0 : ℕ) : ENNReal) + ((2 : ℕ) : ENNReal) / restricted_valuation_mass X 1 E D ≤
      ((2 : ℕ) : ENNReal) := by
    have : (2 : ENNReal) / restricted_valuation_mass X 1 E D ≤ 2 :=
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hμ1)
    simpa using this
  by_cases h_loc_6324 : t' ∈ D
  · have h_loc_11827 : t' ^ 6 - 1 ∈ D := sub_mem (pow_mem h_loc_6324 6) (one_mem D)
    by_cases hT : D.valuation (t' ^ 6 - 1) < 1
    · have hU := number_field_descent_condition_holds_2.valuation_at_sixth_root t' ht' hE D h_le_986 h_loc_6324 hT
      have h_le_8774 := number_field_descent_condition_holds_2.effective_bound_of_prime_power_window h_le_7493 hyp X D h_loc_17123 hU
      refine ⟨t' ^ 6 - 1, 1, hU, ?_, number_field_descent_condition_holds_2.regular_scaled_form_at_sixth_root h_loc_6324 adj_101 i⟩
      have : (2 : ENNReal) / restricted_valuation_mass X 1 E D ≤ 1 :=
        ENNReal.div_le_of_le_mul (a := 2) (b := 1) (c := restricted_valuation_mass X 1 E D)
          (by rw [one_mul]; exact h_le_8774)
      have h2 : (1 : ENNReal) + 2 / restricted_valuation_mass X 1 E D ≤ 2 :=
        calc (1 : ENNReal) + 2 / restricted_valuation_mass X 1 E D ≤ 1 + 1 := add_le_add le_rfl this
          _ = 2 := one_add_one_eq_two
      simpa using h2
    · have h_loc_21124 : (t' ^ 6 - 1)⁻¹ ∈ D := by
        refine (D.valuation_le_one_iff _).1 ?_
        rw [map_inv₀, le_antisymm ((D.valuation_le_one_iff _).2 h_loc_11827) (not_lt.1 hT), inv_one]
      exact ⟨π, 0, hπ.1, h_loc_21264, number_field_descent_condition_holds_2.regular_unscaled_form h_loc_6324 h_loc_21124 i⟩
  · have hs : t'⁻¹ ∈ D := (D.mem_or_inv_mem t').resolve_left h_loc_6324
    have hs1 : D.valuation t'⁻¹ < 1 :=
      (Valuation.one_lt_val_iff _ exc_101).1 (not_le.1 fun h => h_loc_6324 ((D.valuation_le_one_iff _).1 h))
    exact ⟨π, 0, hπ.1, h_loc_21264, number_field_descent_condition_holds_2.regular_unscaled_form_at_infinity exc_101 adj_101 hs hs1 i⟩

end w_arith.ValuedFieldExtensions_1
