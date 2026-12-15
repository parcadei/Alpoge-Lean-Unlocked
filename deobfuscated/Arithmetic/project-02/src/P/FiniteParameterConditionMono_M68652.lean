import P.ExistsChartForParameterFiber_M53953
import P.EffectiveFormBoundMono_M10376
import P.HeightMulLe_M99787

noncomputable section

namespace w_arith.ExtensionMatrices

open AbcStatement_1 NumberField MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds
open Fintype (card)

namespace arithmetic_dedekind_polynomial_condition

theorem finite_parameter_condition_mono {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g g₁ e e₁ : ℕ} {Λ Λ₁ : ℝ}
    (hg : g ≤ g₁) (he : e₁ ≤ e) (hΛ : Λ₁ ≤ Λ) (h : field_tuple_bound g₁ e₁ Λ₁ x) : field_tuple_bound g e Λ x := by
  obtain ⟨s, hs, u, htan, hlo_136, heq, hinf, hfin⟩ := h
  refine ⟨s, hs.trans he, u, fun a p hp => htan a p (specialized_derivation_monomial_condition.effective_form_bound_mono hg hp), fun n hn T => ?_, heq,
    fun v a l => (hinf v a l).trans (Real.exp_le_exp.2 hΛ), hfin⟩
  rcases hlo_136 n (hn.trans hg) T with h | h
  · exact Or.inl (specialized_derivation_monomial_condition.exceptional_mono_1 he h)
  · exact Or.inr h

theorem tuple_bound_of_exceptional_entries {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g e : ℕ} (Λ : ℝ)
    (hx : ∀ l, Exceptional_1 e fun _ : Fin 1 => x l) : field_tuple_bound g e Λ x := by
  refine ⟨0, Nat.zero_le _, fun a => a.elim0, fun a => a.elim0, fun n _ T => ?_, fun _ _ _ _ a => a.elim0,
    fun _ a => a.elim0, fun _ => ⟨fun a => a.elim0, fun a => a.elim0,
      fun _ _ _ => ⟨0, by simp, fun _ => by simp, fun a => a.elim0⟩⟩⟩
  rcases n with _ | n
  · exact Or.inr (linearIndependent_empty_type)
  · left
    obtain ⟨H, h0, hb, he⟩ := hx (T 0)
    have hf : Function.Injective fun _ : Fin 1 => (0 : Fin (n + 1)) := fun a b _ => Subsingleton.elim a b
    refine ⟨rename (fun _ : Fin 1 => (0 : Fin (n + 1))) H,
      fun h => h0 (rename_injective _ hf (h.trans (map_zero _).symm)),
      (bombieri_lang_height_conjecture_holds_1 (Fin 1) (Fin (n + 1)) e 0 H 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    exact he

end arithmetic_dedekind_polynomial_condition

open arithmetic_dedekind_polynomial_condition in
theorem number_field_extension_criterion_7 : field_extension_conditions_of_valuation := by
  intro base stable_subspace_of_commuting_span G H G' _ hGH hL adjoin deep low g ι F _ _ _ x hι hF hx0
  have hH := hL.1
  obtain ⟨J, blo_104⟩ : ∃ J, J = ∑ l, ht (x l) := ⟨_, rfl⟩
  rw [← blo_104]
  have h_loc_16021 : 0 ≤ J := blo_104 ▸ Finset.sum_nonneg fun l _ => Corollaries_1.ht_nonneg_of_number_field (x l)
  have hxJ : ∀ l, ht (x l) ≤ J := fun l =>
    blo_104 ▸ Finset.single_le_sum (fun l _ => Corollaries_1.ht_nonneg_of_number_field (x l)) (Finset.mem_univ l)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 2 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have h_le_2115 : g ≤ g₀ := by rw [hg₀]; nlinarith
  have h1 : g + 1 ≤ H^[1] g := Nat.succ_le_of_lt (hH.weight_lt_of_boundary_bound g)
  have h2 : 2 ≤ H^[1] g := (Nat.le_add_left 2 g).trans (hH.add_two_le_majorant_1 g)
  have h_le_906 : g₀ ≤ H^[3] g := by
    rw [hg₀]
    exact hH.mat_101 (i := 2) (hH.up h2 (by norm_num)) (hH.pow_le_span_bounded_monomials (i := 1) h1 h2)
  have hb : H (H g₀) ≤ G' g := hL.le (hH.apply_le_iterate_succ (hH.apply_le_iterate_succ h_le_906)) (by norm_num)
  by_cases h_loc_18716 : J < H g₀
  · refine finite_parameter_condition_mono le_rfl hb le_rfl (tuple_bound_of_exceptional_entries _ fun l => ?_)
    exact (low (H g₀) F (x l)).1 (hF.trans (h_le_2115.trans (hH.weight_lt_of_boundary_bound _).le)) ((hxJ l).trans h_loc_18716.le)
  · have h_loc_15676 : (H g₀ : ℝ) ≤ J := not_lt.1 h_loc_18716
    have h_loc_14298 : (1 : ℝ) ≤ J := (Nat.one_le_cast.2 (Nat.one_le_of_lt (hH.weight_lt_of_boundary_bound g₀))).trans h_loc_15676
    have h_le_5518 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hF
    have h_loc_23225 : (2 * g : ℝ) ≤ g₀ := by rw [hg₀]; push_cast; nlinarith
    obtain ⟨X₀, h_le_5730⟩ := base
    have hcard : card (ι × Fin (finrank ℚ F + 1)) ≤ g₀ := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul hι (Nat.add_le_add_right hF 1)).trans (by rw [hg₀]; nlinarith)
    have h_loc_19600 : ∀ t : ι × Fin (finrank ℚ F + 1), ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ g₀ * J := fun t =>
      calc ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ finrank ℚ F * (ht (x t.1) + 1) := stable_subspace_of_commuting_span F (x t.1) t.2
        _ ≤ g * (J + J) := mul_le_mul h_le_5518 (add_le_add (hxJ _) h_loc_14298)
          (by linarith [Corollaries_1.ht_nonneg_of_number_field (x t.1)]) (by positivity)
        _ = (2 * g) * J := by ring
        _ ≤ g₀ * J := mul_le_mul_of_nonneg_right h_loc_23225 h_loc_16021
    obtain ⟨X', ε, g₁, ⟨a, ha, -⟩, hg₁, h_le_2344, hle_126⟩ :=
      adjoin X₀ g₀ J (ι × Fin (finrank ℚ F + 1)) (fun t => (minpoly ℚ (x t.1)).coeff t.2) hcard h_loc_19600
        (h_le_5730 H g₀ J h_loc_15676)
    have h_le_5533 : g ≤ g₁ := h_le_2115.trans hg₁
    have hD := deep X' g₁ J ι F x (fun l k => a (l, k)) hle_126 (hι.trans h_le_5533) (hF.trans h_le_5533) hx0
      fun l k => ha (l, k)
    refine finite_parameter_condition_mono h_le_5533 ((hGH g₁).trans ((hH.1 h_le_2344).trans hb)) ?_ hD
    exact div_le_div_of_nonneg_left h_loc_16021 (by positivity) (by exact_mod_cast Nat.add_le_add_right h_le_5533 1)

end w_arith.ExtensionMatrices
