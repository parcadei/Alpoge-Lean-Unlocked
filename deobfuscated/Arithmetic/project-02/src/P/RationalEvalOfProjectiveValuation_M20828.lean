module
public import P.AlgOfSizeMono_M46273
public import P.SmoothCoordinateFrame_M62737
public import P.ExistsAnalyticInverseAdd_M16286
public import P.SpecializationComparison_M44924
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1 field_tower_compatibility

namespace field_tower_compatibility

theorem rational_eval_of_projective_valuation {β K : Type} [Field K] [CharZero K] {y : β → K} (hy : AlgebraicIndependent ℚ y)
    {f : MvPolynomial β ℤ} (hf : f ≠ 0) : aeval y f ≠ 0 := by
  intro h
  have h' : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) f) = 0 := by rw [aeval_map_algebraMap]; exact h
  exact hf (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    ((hy.eq_zero_of_aeval_eq_zero _ h').trans (map_zero _).symm))

theorem is_algebraic_adjoin_of_alg_of_size {β K : Type} [Field K] [CharZero K] {y : β → K} {a : K} {n : ℕ}
    (hy : AlgebraicIndependent ℚ y) (h : Alg_102 n y a) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_ne_zero_173, -, hz⟩ := h
  have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option β => o.elim a y) := fun hi =>
    rational_eval_of_projective_valuation hi h_ne_zero_173 hz
  rw [hy.option_iff_transcendental, Transcendental, not_not] at hnot
  exact IntermediateField.isAlgebraic_adjoin_iff.2 hnot

theorem polynomial_relation_of_independent_subfamily {β h_arg_4987 E Ω : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Algebra E Ω] (W : h_arg_4987 → Ω)
    (p : h_arg_4987 → E) (e : β → h_arg_4987) (y : β → Ω) (q : β → E) (hy : ∀ b, y b = W (e b)) (hq : ∀ b, q b = p (e b))
    (hind : AlgebraicIndependent ℚ y) {a : Ω} {n N : ℕ} (hnN : n ≤ N)
    (trace_bound_of_entry_bounds : ∀ h : MvPolynomial h_arg_4987 ℤ, Bounded_1 N h → aeval W h ≠ 0 → aeval p h ≠ 0) (ha : Alg_102 n y a) :
    ∃ P : Polynomial (MvPolynomial β E), P.eval₂ (aeval y).toRingHom a = 0 ∧ aeval q P.leadingCoeff ≠ 0 := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := ha
  set compatible_residue_maps := optionEquivLeft ℤ β H
  refine ⟨compatible_residue_maps.map (MvPolynomial.map (Int.castRingHom E)), (eval_two_option_equiv_left_eq_aeval_1 H a y).trans h_loc_9833, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom E) : MvPolynomial β ℤ →+* MvPolynomial β E) :=
    MvPolynomial.map_injective _ (Int.cast_injective)
  rw [Polynomial.leadingCoeff_map_of_injective hinj, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_ne_zero_311 : compatible_residue_maps.leadingCoeff ≠ 0 := fun h =>
    h_ne_zero_173 ((optionEquivLeft ℤ β).injective ((Polynomial.leadingCoeff_eq_zero.1 h).trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_20420, -⟩ := bombieri_lang_height_conjecture_holds_1 β h_arg_4987 n N 0 0
  have hb : Bounded_1 n compatible_residue_maps.leadingCoeff := (h_loc_20420 H h_loc_24104).2 _
  have h_le_3292 : Bounded_1 N compatible_residue_maps.leadingCoeff := (bombieri_lang_height_conjecture_holds_1 β h_arg_4987 n N compatible_residue_maps.leadingCoeff 0).1 hnN hb
  obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := bombieri_lang_height_conjecture_holds_1 β h_arg_4987 N N compatible_residue_maps.leadingCoeff compatible_residue_maps.leadingCoeff
  have h_loc_4569 : W ∘ e = y := funext fun b => (hy b).symm
  have hpe : p ∘ e = q := funext fun b => (hq b).symm
  have h1 := trace_bound_of_entry_bounds (rename e compatible_residue_maps.leadingCoeff) (h_loc_25116 h_le_3292 e) (by
    rw [aeval_rename, h_loc_4569]; exact rational_eval_of_projective_valuation hind h_ne_zero_311)
  rwa [aeval_rename, hpe] at h1

theorem alg_of_size_reindex_inl {α β K : Type} [CommRing K] {y₁ : α → K} {y₂ : β → K} {a : K} {n : ℕ}
    (h : Alg_102 n y₁ a) : Alg_102 n (Sum.elim y₁ y₂) a := by
  obtain ⟨H, h_ne_zero_173, hb, hz⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := bombieri_lang_height_conjecture_holds_1 (Option α) (Option (α ⊕ β)) n n H H
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => h_ne_zero_173 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), h_loc_25116 hb _, ?_⟩
  have e : (fun o : Option (α ⊕ β) => o.elim a (Sum.elim y₁ y₂)) ∘ Option.map Sum.inl =
      fun o : Option α => o.elim a y₁ := by
    funext o; cases o <;> rfl
  rw [aeval_rename, e]
  exact hz

theorem derivation_of_polynomial_relation {β L : Type} [Field L] [CharZero L] [Fintype β] [DecidableEq β] (D : Derivation ℚ L L)
    (P : MvPolynomial (Option β) ℤ) (a : L) (y : β → L) (b : β) (hD : ∀ s, D (y s) = if s = b then 1 else 0)
    (hP : aeval (fun o : Option β => o.elim a y) P = 0)
    (h0 : aeval (fun o : Option β => o.elim a y) (pderiv none P) ≠ 0) :
    D a = -aeval (fun o : Option β => o.elim a y) (pderiv (some b) P) /
      aeval (fun o : Option β => o.elim a y) (pderiv none P) := by
  have h := IntegralExtensions_2.derivation_aeval_eq_sum (D.restrictScalars ℤ) (fun o : Option β => o.elim a y) P
  rw [hP, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, Derivation.restrictScalars_apply, hD, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [eq_div_iff h0]
  linear_combination (-1 : L) * h

end field_tower_compatibility

theorem field_tower_compatible : field_tower_compatibility := by
  intro G G' hG h_arg_3734 hL g γ ι E _ _ _ _ _ _ _ c x hcard
  classical
  obtain ⟨⟨-, -, hlo_138, -, har_101, -, h_loc_22093, -⟩, -⟩ := h_arg_3734
  obtain ⟨hlt, -, -, exists_strip_exp_power, -⟩ := polynomial_presentation_property G hG
  obtain ⟨m₀, Ω, _, _, _, W', T', hgm, h_measurable_43, commuting_matrix_polynomial_relation, hle_123, log_height_le_of_size_bound, trace_bound_of_entry_bounds⟩ :=
    hL g (γ ⊕ ι) E (Sum.elim c x) (by rw [Fintype.card_sum]; omega)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_loc_16460 : ∀ k ≤ 48, G^[k] (G (m₀ + 1)) ≤ G^[50] m₀ := by
    intro k hk
    have e1 : G^[k] (G (m₀ + 1)) = G^[k + 1] (m₀ + 1) := (Function.iterate_succ_apply G k (m₀ + 1)).symm
    have e2 : G^[k + 1] (G m₀) = G^[k + 2] m₀ := (Function.iterate_succ_apply G (k + 1) m₀).symm
    rw [e1]
    calc G^[k + 1] (m₀ + 1) ≤ G^[k + 1] (G m₀) := exists_strip_exp_power _ _ _ _ le_rfl (hlt m₀)
      _ = G^[k + 2] m₀ := e2
      _ ≤ G^[50] m₀ := exists_strip_exp_power _ _ _ _ (by omega) le_rfl
  have h_le_2360 : g ≤ G (m₀ + 1) := le_trans hgm (le_trans (Nat.le_succ m₀) (hlt (m₀ + 1)).le)
  obtain ⟨N, hN⟩ : ∃ N, G^[50] m₀ = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, G (m₀ + 1) = m := ⟨_, rfl⟩
  rw [hN] at h_measurable_43 trace_bound_of_entry_bounds h_loc_16460
  rw [hm] at h_loc_16460 h_le_2360
  have hmN : ∀ k ≤ 48, G^[k] m ≤ N := h_loc_16460
  have hmm : ∀ k, m ≤ G^[k] m := fun k => exists_strip_exp_power 0 k m m (Nat.zero_le k) le_rfl
  have h_le_1022 : ∀ b, 2 * b ≤ G b := fun b => le_trans
    (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 0 < b + 2) (by omega : 2 ≤ b + 2))) (hG.2 b)
  have h_le_4164 : 2 * G m ≤ N := le_trans (h_le_1022 (G m)) (hmN 2 (by omega))
  obtain ⟨U, T, h_loc_18550, h_arg_9644, h_arg_6254⟩ := exists_filtered_section_pair (fun j => W' (.inl j)) (fun i => W' (.inr i))
  set v' : U ⊕ T → Ω := Sum.elim (fun u : U => W' (.inl u)) fun t : T => W' (.inr t) with hv'
  let e : U ⊕ T → γ ⊕ ι := Sum.elim (fun u => .inl u) fun t => .inr t
  have h_loc_20351 : ∀ s, v' s = W' (e s) := by rintro (s | s) <;> rfl
  have h_le_3177 : AlgebraicIndependent E v' := h_loc_18550.extendScalars E
  have hvU : AlgebraicIndependent ℚ (fun u : U => W' (.inl u)) := h_loc_18550.comp Sum.inl Sum.inl_injective
  have h_loc_20395 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have h_loc_25005 : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have h_le_5210 : T'.card ≤ Fintype.card γ + Fintype.card ι := by
    have := Finset.card_le_univ T'; rwa [Fintype.card_sum] at this
  let B : FinitelyIndexedField := { K := Ω, τ := T', y := fun t => W' t, indep := hle_123.1.restrictScalars (algebraMap ℚ E).injective }
  have h_loc_19253 : ∀ j, Alg_102 m (fun u : U => W' (.inl u)) (W' (.inl j)) := by
    intro j
    rw [← hm]
    refine hlo_138 B (m₀ + 1) (Option U) (fun o => o.elim (W' (.inl j)) fun u : U => W' (.inl u)) ⟨?_, ?_, ?_⟩ ?_
    · show Fintype.card T' ≤ m₀ + 1
      rw [Fintype.card_coe]; omega
    · rw [Fintype.card_option, Fintype.card_coe]; omega
    · rintro (_ | u) <;> exact alg_111 (Nat.le_succ _) (log_height_le_of_size_bound _)
    · rw [hvU.option_iff_transcendental, Transcendental, not_not]; exact h_arg_9644 j
  have h_loc_8053 : ∀ i, Alg_102 m v' (W' i) := by
    rintro (j | i)
    · exact alg_of_size_reindex_inl (h_loc_19253 j)
    · rw [← hm]
      refine hlo_138 B (m₀ + 1) (Option (U ⊕ T)) (fun o => o.elim (W' (.inr i)) v') ⟨?_, ?_, ?_⟩ ?_
      · show Fintype.card T' ≤ m₀ + 1
        rw [Fintype.card_coe]; omega
      · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
      · rintro (_ | s)
        · exact alg_111 (Nat.le_succ _) (log_height_le_of_size_bound _)
        · show Alg_102 (m₀ + 1) (fun t : T' => W' t) (v' s)
          rw [h_loc_20351]; exact alg_111 (Nat.le_succ _) (log_height_le_of_size_bound _)
      · rw [h_loc_18550.option_iff_transcendental, Transcendental, not_not]; exact h_arg_6254 i
  have hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W' (.inl u)).toRingHom (W' (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0 := fun j =>
    polynomial_relation_of_independent_subfamily W' (Sum.elim c x) (fun u : U => .inl u) _ _ (fun _ => rfl) (fun _ => rfl) hvU (hmN 0 (by omega))
      trace_bound_of_entry_bounds (h_loc_19253 j)
  have hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval v').toRingHom (W' (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0 := fun i =>
    polynomial_relation_of_independent_subfamily W' (Sum.elim c x) e v' _ h_loc_20351 (by rintro (s | s) <;> rfl) h_loc_18550 (hmN 0 (by omega)) trace_bound_of_entry_bounds (h_loc_8053 (.inr i))
  obtain ⟨K₀, _, _, h_loc_13854, h_arg_11835, hadj, h_arg_5865, h_loc_20550⟩ := algebraic_independent_sum_restriction W' c x U T h_le_3177 commuting_matrix_polynomial_relation hinl hinr
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  set w : γ ⊕ ι → K₀ := Sum.elim (fun j => algebraMap E K₀ (c j)) h_loc_13854 with hw
  let F := gen W'
  let W : γ ⊕ ι → F := fun i => ⟨W' i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have h_analytic_53 : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, algebraMap F Ω (aeval W f) = aeval W' f := fun f =>
    (aeval_int_comp_ring_hom (algebraMap F Ω) W f).symm
  have h_ne_zero_699 : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, aeval W f ≠ 0 → aeval W' f ≠ 0 := fun f hf h0 =>
    hf ((algebraMap F Ω).injective ((h_analytic_53 f).trans (h0.trans (map_zero _).symm)))
  have hgen : gen W = ⊤ := by
    have is_unit_of_matrix_base_change : (gen W).map F.val = F := by
      show (IntermediateField.adjoin ℚ (Set.range W)).map F.val = IntermediateField.adjoin ℚ (Set.range W')
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← IntermediateField.comap_map F.val (gen W), is_unit_of_matrix_base_change]
    exact eq_top_iff.2 fun y _ => y.2
  set v : U ⊕ T → F := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t) with h_arg_12360
  have h_loc_23247 : algebraMap F Ω ∘ v = v' := by funext s; rcases s with s | s <;> rfl
  have wed_100 : AlgebraicIndependent ℚ v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ F Ω) (by
      have hc : ⇑(IsScalarTower.toAlgHom ℚ F Ω) ∘ v = v' := by
        funext s; rcases s with s | s <;> rfl
      rw [hc]; exact h_loc_18550)
  have h_loc_16228 : AlgebraicIndependent ℚ (fun u : U => W (.inl u)) := wed_100.comp Sum.inl Sum.inl_injective
  have hsize : ∀ i, Alg_102 m v (W i) := fun i =>
    alg_of_size_of_map_1 (algebraMap F Ω) (algebraMap F Ω).injective (by rw [h_loc_23247]; exact h_loc_8053 i)
  have h_loc_19637 : ∀ j, Alg_102 m (fun u : U => W (.inl u)) (W (.inl j)) := fun j =>
    alg_of_size_of_map_1 (algebraMap F Ω) (algebraMap F Ω).injective (h_loc_19253 j)
  choose D hD using fun t : T => IntegralExtensions_2.exists_derivation_of_algebraic_independent (E := ℚ) (C := F) (K := F) wed_100
    (Sum.elim (fun _ : U => (0 : F)) fun t' : T => if t = t' then 1 else 0)
  choose D₀ h_loc_8654 using fun t : T => IntegralExtensions_2.exists_derivation_of_algebraic_independent (E := E) (C := K₀) (K := K₀) h_arg_5865.1
    (fun t' : T => if t = t' then (1 : K₀) else 0)
  have h_loc_24154 : ∀ t j, D t (W (.inl j)) = 0 := by
    intro t j
    refine IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D t) (S := Set.range fun u : U => W (.inl u)) ?_
      (is_algebraic_adjoin_of_alg_of_size h_loc_16228 (h_loc_19637 j))
    rintro _ ⟨u, rfl⟩
    exact hD t (.inl u)
  have hspec : Specialises_1 W w := by
    intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← h_analytic_53, hf, map_zero]
    have h2 := h_arg_11835 _ h1
    rwa [aeval_map_algebraMap] at h2
  obtain ⟨z, h_loc_22856, h_loc_5154⟩ := cone_condition_of_prime_windows W w hspec
  have hnz : ∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 N h → aeval W h ≠ 0 → aeval w h ≠ 0 := fun h hb hW hw0 =>
    trace_bound_of_entry_bounds h hb (h_ne_zero_699 h hW) (aeval_sum_relation c h_loc_13854 x h_loc_20550 h hw0)
  have h_mem_2367 : ∀ i, W i ∈ z.A ∧ z.val (W i) = w i := by
    intro i
    have := h_loc_22856 (X i) 1 (by simp)
    simpa using this
  have hquot : ∀ (a : F) (p q : MvPolynomial (γ ⊕ ι) ℤ), Bounded_1 N p → Bounded_1 N q → aeval W q ≠ 0 →
      aeval W q * a = aeval W p → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := by
    intro a p q hp hq tan_101 hqa
    have ha : a = aeval W p / aeval W q := by rw [eq_div_iff tan_101, mul_comm]; exact hqa
    obtain ⟨hmem, com_102⟩ := h_loc_22856 p q (hnz q hq tan_101)
    refine ⟨by rw [ha]; exact hmem, fun ha0 => ?_⟩
    have hp0 : aeval W p ≠ 0 := fun h0 => ha0 (by rw [ha, h0, zero_div])
    rw [ha, com_102]
    exact div_ne_zero (hnz p hp hp0) (hnz q hq tan_101)
  let B' : FinitelyIndexedField := { K := F, τ := U ⊕ T, y := v, indep := wed_100 }
  have h_le_3292 : ∀ k ≤ 48, ∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded_1 (G^[k] m) h → Bounded_1 N h := fun k hk h hb =>
    (bombieri_lang_height_conjecture_holds_1 _ Unit _ _ h h).1 (hmN k hk) hb
  have h_loc_2985 : ∀ t i, D t (W i) ∈ z.A ∧ z.val (D t (W i)) = D₀ t (w i) := by
    intro t i
    obtain ⟨P, hPb, hP, h0⟩ := h_loc_22093 B' m (W i) (hsize i)
    let embed_doubled_index : Option (U ⊕ T) → γ ⊕ ι := fun o => o.elim i e
    have h_loc_25116 : ∀ {L : Type} [CommRing L] (Z : γ ⊕ ι → L) (Q : MvPolynomial (Option (U ⊕ T)) ℤ),
        aeval Z (rename embed_doubled_index Q) = aeval (fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s)) Q := by
      intro L _ Z Q
      have hc : Z ∘ embed_doubled_index = fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s) := by
        funext o; cases o <;> rfl
      rw [aeval_rename, hc]
    have hyv : (fun o : Option (U ⊕ T) => o.elim (W i) v) = fun o => o.elim (W i) fun s => W (e s) := by
      funext o; rcases o with _ | s | s <;> rfl
    have hP' : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) P = 0 := by rw [← hyv]; exact hP
    have h_loc_23187 : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) (pderiv none P) ≠ 0 := by
      rw [← hyv]; exact h0
    have hb2 : ∀ o, Bounded_1 N (rename embed_doubled_index (pderiv o P)) := by
      intro o
      obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := bombieri_lang_height_conjecture_holds_1 (Option (U ⊕ T)) (γ ⊕ ι) (G m) (G m) P P
      obtain ⟨hmono, -, -, -, -, -, -, -, -, h_arg_1326, -⟩ :=
        bombieri_lang_height_conjecture_holds_1 (Option (U ⊕ T)) (γ ⊕ ι) N N (pderiv o P) (pderiv o P)
      exact h_arg_1326 ((bombieri_lang_height_conjecture_holds_1 (Option (U ⊕ T)) Unit (2 * G m) N (pderiv o P) 0).1 h_le_4164 (hpd hPb o)) embed_doubled_index
    have h_le_3709 := derivation_of_polynomial_relation (D t) P (W i) (fun s => W (e s)) (.inr t) (by
      rintro (u | t')
      · show D t (v (.inl u)) = _
        rw [hD t (.inl u)]
        simp
      · refine (hD t (.inr t')).trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP' h_loc_23187
    have hB0 : aeval W (rename embed_doubled_index (pderiv none P)) ≠ 0 := by rw [h_loc_25116]; exact h_loc_23187
    have h_loc_2549 : D t (W i) = aeval W (-rename embed_doubled_index (pderiv (some (.inr t)) P)) / aeval W (rename embed_doubled_index (pderiv none P)) := by
      rw [h_le_3709, map_neg, h_loc_25116, h_loc_25116]
    obtain ⟨hmem, com_102⟩ := h_loc_22856 _ _ (hnz _ (hb2 none) hB0)
    refine ⟨by rw [h_loc_2549]; exact hmem, ?_⟩
    have hP0 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) P = 0 := by
      rw [← h_loc_25116]; exact hspec _ (by rw [h_loc_25116]; exact hP')
    have h_loc_19828 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) (pderiv none P) ≠ 0 := by
      rw [← h_loc_25116]; exact hnz _ (hb2 none) hB0
    have hK0 := derivation_of_polynomial_relation ((D₀ t).restrictScalars ℚ) P (w i) (fun s => w (e s)) (.inr t) (by
      rintro (u | t')
      · show D₀ t (algebraMap E K₀ (c u)) = _
        rw [Derivation.map_algebraMap]
        simp
      · refine (h_loc_8654 t t').trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP0 h_loc_19828
    rw [h_loc_2549, com_102]
    rw [Derivation.restrictScalars_apply] at hK0
    rw [hK0, map_neg, h_loc_25116, h_loc_25116]
  refine ⟨m, F, K₀, inferInstance, inferInstance, inferInstance, inferInstance, W, U, T, h_loc_13854, D, D₀, z, ?_⟩
  refine ⟨h_le_2360, ?_, hgen, wed_100, hsize, fun t => ⟨h_loc_24154 t, fun t' => hD t (.inr t')⟩, ?_, ?_, hadj, h_arg_5865, h_loc_20550,
    fun j => (h_mem_2367 (.inl j)).2, fun l => (h_mem_2367 (.inr l)).2, fun t a ha => h_loc_5154 (D t) ((D₀ t).restrictScalars ℚ)
      (fun i => h_loc_2985 t i) a ha, ?_⟩
  · calc G^[30] m ≤ N := hmN 30 (by omega)
      _ ≤ G' g := h_measurable_43
  · intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← h_analytic_53, hf, map_zero]
    have h2 := commuting_matrix_polynomial_relation _ h1
    rwa [aeval_map_algebraMap] at h2
  · intro h hb hW
    exact trace_bound_of_entry_bounds h (h_le_3292 30 (by omega) h hb) (h_ne_zero_699 h hW)
  · intro a ha
    obtain ⟨p, q, hp, hq, tan_101, hqa⟩ := har_101 B' (G^[25] m) (γ ⊕ ι) W a
      ⟨by show Fintype.card (U ⊕ T) ≤ _; rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          exact le_trans (by omega) (le_trans h_le_2360 (hmm 25)),
        by rw [Fintype.card_sum]; exact le_trans (by omega) (le_trans h_le_2360 (hmm 25)),
        fun l => alg_111 (hmm 25) (hsize l)⟩ ha (by rw [hgen]; exact IntermediateField.mem_top)
    have h_loc_8462 : G (G^[25] m) = G^[26] m := (Function.iterate_succ_apply' G 25 m).symm
    rw [h_loc_8462] at hp hq
    exact hquot a p q (h_le_3292 26 (by omega) p hp) (h_le_3292 26 (by omega) q hq) tan_101 hqa

end Corollaries_1.LogCotangent_1
