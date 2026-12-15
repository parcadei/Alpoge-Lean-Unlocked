module

public import P.SequenceBound_M61491

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Real MvPolynomial AbcStatement_1 Corollaries_1.is_local_equation_pair

private def ideal_elimination_bound_condition (N k d t : ℕ) (I : Ideal (MvPolynomial (Fin N) ℚ)) (n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, admissible_tuple e →
    ideal_point_condition I e → ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → eval x G ≠ 0 →
        ∑ i, family_height (translate_family e (x i)) ≤ vector_pair_norm e x +
          1 / ((t : ℝ) + 1) * family_height (extended_coordinate_tuple e x) + (log |(discr L : ℝ)| / d + C)

private lemma ideal_elimination_bound_condition.mono {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)} {n C n' C' : ℕ}
    (h : ideal_elimination_bound_condition N k d t I n C) (hn : n ≤ n') (hC : C ≤ C') : ideal_elimination_bound_condition N k d t I n' C' := by
  intro L _ _ hd e he hz
  obtain ⟨G, hne_106, h_le_7775, hG⟩ := h L hd e he hz
  refine ⟨G, hne_106, h_le_7775.trans hn, fun x hx h_ne_zero_1114 => (hG x hx h_ne_zero_1114).trans ?_⟩
  gcongr

private lemma ideal_bound_of_no_points {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    (h : ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L), admissible_tuple e → ¬ ideal_point_condition I e) :
    ideal_elimination_bound_condition N k d t I 0 0 :=
  fun L _ _ _ e he hz => (h L e he hz).elim

private lemma ideal_point_sup_span {N : ℕ} {L : Type} [Field L] [CharZero L]
    {I : Ideal (MvPolynomial (Fin N) ℚ)} {f : MvPolynomial (Fin N) ℚ} {e : Fin N → L}
    (hI : ideal_point_condition I e) (hf : aeval e f = 0) : ideal_point_condition (I ⊔ Ideal.span {f}) e := by
  have hle : I ⊔ Ideal.span {f} ≤ RingHom.ker (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L) :=
    sup_le (fun p hp => RingHom.mem_ker.2 (hI p hp))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hf))
  exact fun p hp => RingHom.mem_ker.1 (hle hp)

private lemma ideal_lt_sup_span_singleton {N : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    {f : MvPolynomial (Fin N) ℚ} (hf : f ∉ I) : I < I ⊔ Ideal.span {f} :=
  lt_of_le_of_ne le_sup_left fun h =>
    hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))

private lemma ideal_bound_of_larger_ideals (hPL : uniform_error_bound_2 degree_scale_bound_1) {N k d t : ℕ}
    {I : Ideal (MvPolynomial (Fin N) ℚ)} (hI : rational_ideal_condition I)
    (ih : ∀ J, I < J → ∃ n C : ℕ, ideal_elimination_bound_condition N k d t J n C) :
    ∃ n C : ℕ, ideal_elimination_bound_condition N k d t I n C := by
  obtain ⟨G, C₀, ⟨μ, hμ⟩, hG⟩ := hPL N k d I hI (1 / ((t : ℝ) + 1)) (by positivity)
  obtain ⟨n, C, blo_104⟩ := ih _ (ideal_lt_sup_span_singleton hμ)
  refine ⟨max n G.totalDegree, max C ⌈C₀⌉₊, fun L _ _ hd e he hz => ?_⟩
  by_cases hc : aeval e (G.coeff μ) = 0
  · exact (blo_104.mono (le_max_left _ _) (le_max_left _ _)) L hd e he (ideal_point_sup_span hz hc)
  set φ := (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L).toRingHom
  refine ⟨map φ G, fun h => hc ?_, (Finset.sup_mono (support_map_subset _ _)).trans
    (le_max_right _ _), fun x hx h_ne_zero_1114 => ?_⟩
  · simpa [coeff_map, φ] using congrArg (fun p => p.coeff μ) h
  have hle := hG L hd e x hz he hx (by rwa [eval_nested_mv_polynomial, ← eval_map])
  have hC : C₀ ≤ (max C ⌈C₀⌉₊ : ℕ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right C ⌈C₀⌉₊)
  simp only [degree_scale_bound_1] at hle
  linarith

private lemma exists_ideal_point_bound (hPL : uniform_error_bound_2 degree_scale_bound_1) (N k d t : ℕ)
    (I : Ideal (MvPolynomial (Fin N) ℚ)) : ∃ n C : ℕ, ideal_elimination_bound_condition N k d t I n C := by
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hI : rational_ideal_condition I
  · exact ideal_bound_of_larger_ideals hPL hI ih
  by_cases hfg : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I
  · obtain ⟨f, g, hfg, hf, hg⟩ := hfg
    obtain ⟨n, C, hF⟩ := ih _ (ideal_lt_sup_span_singleton hf)
    obtain ⟨n', C', hG⟩ := ih _ (ideal_lt_sup_span_singleton hg)
    refine ⟨max n n', max C C', fun L _ _ hd e he hz => ?_⟩
    have h0 : aeval e f * aeval e g = 0 := by simpa using hz _ hfg
    rcases mul_eq_zero.1 h0 with h | h
    · exact hF.mono (le_max_left _ _) (le_max_left _ _) L hd e he (ideal_point_sup_span hz h)
    · exact hG.mono (le_max_right _ _) (le_max_right _ _) L hd e he (ideal_point_sup_span hz h)
  refine ⟨0, 0, ideal_bound_of_no_points fun L _ _ e he hz => hI ⟨?_, fun a ha => ?_,
    fun a b hab h => ?_⟩⟩
  · refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {f g} h => ?_⟩
    · simpa using hz 1 (htop ▸ Submodule.mem_top)
    · by_contra! eva_108
      exact hfg ⟨f, g, h, eva_108⟩
  · exact he.2 a (by simpa using hz _ ha)
  · exact he.1.ne hab (sub_eq_zero.1 (by simpa using hz _ h))

theorem number_field_ideal_estimate_6 : dedekind_field_condition_42 := by
  intro hPL N k d t
  obtain ⟨n, C, h⟩ := exists_ideal_point_bound hPL N k d t ⊥
  exact ⟨n, C, fun L _ _ hd e he => h L hd e he fun p hp => by simp [Ideal.mem_bot.1 hp]⟩

end Corollaries_1.ArithmeticHeights_1
