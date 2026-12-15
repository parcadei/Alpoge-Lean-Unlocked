module

public import P.ExistsSectionDerivativeMatrix_M93135
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

public section

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P 0).1 h hP

private theorem height_polynomial_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : g ≤ g') (hq : height_polynomial_bound g q) : height_polynomial_bound g' q :=
  ⟨hq.1.trans h, fun k => effective_form_bound_mono h (hq.2 k)⟩

private theorem bounded_rename_of_le {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded_1 g P) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_neg {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P 0).2.2.2.2.1 hP

private theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem degree_coeff_bound_variable {σ : Type} (l : σ) : Bounded_1 1 (X l : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 l

private theorem bounded_zero_1 {σ : Type} (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private def split_erase_index {ι β : Type} [DecidableEq ι] {T : Finset ι} (i : ι) (b : β) (l : T) :
    β ⊕ T.erase i :=
  if h : l.1 = i then .inl b else .inr ⟨l.1, Finset.mem_erase.2 ⟨h, l.2⟩⟩

private theorem sum_elim_erase_comp {ι β F : Type} [DecidableEq ι] {T : Finset ι} {i : ι}
    (b : β) (t : ι → F) (v : β → F) (wed_100 : v b = t i) :
    Sum.elim v (fun l : T.erase i => t l) ∘ split_erase_index i b = fun l : T => t l := by
  funext l
  by_cases h : l.1 = i
  · simp [split_erase_index, h, wed_100]
  · simp [split_erase_index, h]

theorem polynomial_core_hypothesis : index_block_hypothesis := by
  intro G G' hGG' h_loc_11122 h_loc_23042 ι F _ _ _ g T i t x _ hti hx
  have h_loc_23921 := polynomial_presentation_property G hGG'.1
  have hlt : ∀ b, b < G b := h_loc_23921.1
  set w : T.erase i → F := fun l => t l
  set u : T → F := fun l => t l
  obtain ⟨μ, h_loc_15469, h_loc_13164, h_arg_5238, h_ne_zero_748, -⟩ := h_loc_23042 _ F g w (t i) hti
  obtain ⟨ν, h_loc_16993, h_mem_1821, h_loc_23017, h_loc_23605, -⟩ := h_loc_23042 _ F g u x hx
  set a := ν.leadingCoeff
  have weighted_polynomial_element_1 : height_polynomial_bound (G g) (Polynomial.X - Polynomial.C (rename (split_erase_index i ()) a)) := by
    refine ⟨by rw [Polynomial.natDegree_X_sub_C]; have := hlt g; omega, fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa using bounded_neg (bounded_rename_of_le (split_erase_index i ()) (h_loc_16993.2 ν.natDegree))
    · simpa using bounded_of_variable_or_constant (G g)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using bounded_zero_1 (G g)
  obtain ⟨χ, e, h_le_6613, h_arg_8333, h_loc_18004⟩ := h_loc_11122 (T.erase i) Unit (G g) (fun _ => μ)
    (Polynomial.X - Polynomial.C (rename (split_erase_index i ()) a)) (by have := hlt g; simp; omega)
    (fun _ => ⟨h_loc_15469, h_loc_13164⟩) weighted_polynomial_element_1 (Polynomial.monic_X_sub_C _)
  have h_loc_21700 : eval_nested_polynomial w (aeval u a) χ = 0 := by
    have hs : Sum.elim (fun _ : Unit => t i) w ∘ split_erase_index i () = u :=
      sum_elim_erase_comp () t _ rfl
    refine h_loc_18004 F w (fun _ => t i) _ (fun _ => h_ne_zero_748) ?_
    simp [eval_nested_polynomial, aeval_rename, hs]
  have hua : aeval u a ≠ 0 := h_loc_23017
  let _ : Invertible (aeval u a) := invertibleOfNonzero hua
  have h_loc_12697 : weighted_scalar_condition (G (G g)) w (aeval u a)⁻¹ := by
    refine ⟨χ.reverse, ⟨(Polynomial.reverse_natDegree_le χ).trans h_le_6613.1, fun k => ?_⟩, ⟨0, ?_⟩, ?_⟩
    · rw [Polynomial.coeff_reverse]
      exact h_le_6613.2 _
    · simpa [Polynomial.coeff_zero_reverse, h_arg_8333] using pow_ne_zero e h_arg_5238
    · rw [← invOf_eq_inv]
      exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ χ).2 h_loc_21700
  obtain ⟨ρ, h_loc_21028, h_loc_11599, h_le_5360, hρr, -⟩ := h_loc_23042 _ F (G (G g)) w _ h_loc_12697
  set h : Polynomial (MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := Polynomial.X ^ ν.natDegree +
    Polynomial.C (X (.inl 1)) * ν.eraseLead.map (rename (split_erase_index i (0 : Fin 2))).toRingHom
  have h_le_5658 : G g ≤ G (G (G g)) := (hlt _).le.trans (hlt _).le
  have h_le_545 : h.natDegree ≤ ν.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
    exact (Polynomial.eraseLead_natDegree_le _).trans (Nat.sub_le _ _)
  have h_monic_45 : h.Monic := by
    refine (Polynomial.monic_X_pow _).add_of_left (Polynomial.degree_lt_degree ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_map_le.trans_lt ?_)
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.eraseLead_natDegree_le _).trans_lt (Nat.sub_lt h_mem_1821 one_pos)
  have h_loc_13043 : height_polynomial_bound (G (G (G g))) h := by
    refine ⟨h_le_545.trans (h_loc_16993.1.trans h_le_5658), fun k => ?_⟩
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.eraseLead_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hk : k = ν.natDegree
    · simpa [hk] using bounded_of_variable_or_constant _
    · simp only [hk, ↓reduceIte, zero_add]
      have hle : 1 + G g ≤ G (G (G g)) := by
        have := hlt (G g)
        have := hlt (G (G g))
        omega
      have hX : Bounded_1 1 (X (.inl 1) : MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := degree_coeff_bound_variable _
      have hr := bounded_rename_of_le (split_erase_index i (0 : Fin 2)) (h_loc_16993.2 k)
      exact effective_form_bound_mono hle (mv_polynomial_mul_bounded_add hX hr)
  obtain ⟨χ', e', h_arg_3021, h_arg_5806, h_arg_8514⟩ := h_loc_11122 (T.erase i) (Fin 2) (G (G (G g))) ![μ, ρ] h
    (by have := hlt (G (G g)); have := hlt (G g); have := hlt g; simp; omega)
    (by simp [Fin.forall_fin_two, h_loc_13164, h_loc_11599, h_loc_21028, height_polynomial_bound_mono h_le_5658 h_loc_15469]) h_loc_13043 h_monic_45
  have hxr : eval_nested_polynomial w x χ' = 0 := by
    refine h_arg_8514 F w ![t i, (aeval u a)⁻¹] x (by simp [Fin.forall_fin_two, h_ne_zero_748, hρr]) ?_
    have hs : Sum.elim ![t i, (aeval u a)⁻¹] w ∘ split_erase_index i (0 : Fin 2) = u :=
      sum_elim_erase_comp 0 t _ rfl
    have hc : (aeval (R := ℤ) (Sum.elim ![t i, (aeval u a)⁻¹] w)).toRingHom.comp
        (rename (R := ℤ) (split_erase_index i (0 : Fin 2))).toRingHom = (aeval (R := ℤ) u).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, hs]
    have hν := h_loc_23605
    rw [eval_nested_polynomial, ← Polynomial.eraseLead_add_C_mul_X_pow ν] at hν
    simp only [eval_nested_polynomial, h, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_map, hc] at hν ⊢
    rw [eq_neg_of_add_eq_zero_left hν]
    simp [a, hua]
  refine ⟨χ', height_polynomial_bound_mono ?_ h_arg_3021, ⟨χ'.natDegree, ?_⟩, hxr⟩
  · exact (h_loc_23921.2.2.2.1 4 99 g g (by norm_num) le_rfl).trans (hGG'.2 g)
  · simpa [h_arg_5806, Fin.prod_univ_two] using pow_ne_zero e' (mul_ne_zero h_arg_5238 h_le_5360)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
