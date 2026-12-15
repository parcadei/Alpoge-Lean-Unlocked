import P.ExistsGeometricBoundOfGenerators_M55803

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial NumberField V.SchemeSetting_1 V.EffectiveForm_1 Computable

namespace ordered_root_data_reduction

def con_101 (G : ℕ → ℕ) (a t : ℕ) : ℕ := a * a + a + 1 + (G t + t)

def norm_kronecker_eq_mul (G : ℕ → ℕ) (L : List ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => con_101 G (norm_kronecker_eq_mul G L k) (L.getD k 0)

lemma comparison_family_bound (G : ℕ → ℕ) (a t : ℕ) : a ≤ con_101 G a t ∧ a * a + a + 1 ≤ con_101 G a t ∧ G t + t ≤ con_101 G a t := by
  unfold con_101; generalize a * a = p; generalize G t = q; omega

lemma supported_mono_of_le (G : ℕ → ℕ) (L : List ℕ) : Monotone (norm_kronecker_eq_mul G L) :=
  monotone_nat_of_le_succ fun _ => (comparison_family_bound G _ _).1

lemma get_default_le_prefix_bound (G : ℕ → ℕ) (L : List ℕ) (k : ℕ) : L.getD k 0 ≤ norm_kronecker_eq_mul G L (k + 1) := by
  have := (comparison_family_bound G (norm_kronecker_eq_mul G L k) (L.getD k 0)).2.2
  simp only [norm_kronecker_eq_mul]; omega

lemma prefix_eval_append (G : ℕ → ℕ) (L M : List ℕ) : ∀ k ≤ L.length, norm_kronecker_eq_mul G (L ++ M) k = norm_kronecker_eq_mul G L k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [norm_kronecker_eq_mul]
    rw [prefix_eval_append G L M k (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]

lemma computable_get_default_zero {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => (f a).getD (g a) 0 :=
  (option_getD (list_getElem?.comp hf hg) (const 0)).of_eq fun a => by simp [List.getD_eq_getElem?_getD]

lemma computable_nat_add_1 : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp

lemma computable_pointwise_mul : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp

lemma computable_power_series_lift_succ {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (con_101 G) :=
  computable_nat_add_1.comp (computable_nat_add_1.comp (computable_nat_add_1.comp (computable_pointwise_mul.comp fst fst) fst) (const 1))
    (computable_nat_add_1.comp (hG.comp snd) snd)

lemma computable_prefix_bound {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (norm_kronecker_eq_mul G) := by
  refine (nat_rec snd (const 2) (h := fun p q => con_101 G q.2 (p.1.getD q.1 0))
    ((computable_power_series_lift_succ hG).comp (snd.comp snd) (computable_get_default_zero (fst.comp fst) (fst.comp snd)))).of_eq fun p => ?_
  obtain ⟨L, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => con_101 G a (L.getD k 0)) ih

lemma ideal_pair_compatibility_mono (hB : bombieri_lang_height_conjecture_1) {s s' : ℕ} {T : List ℕ} {x : ℕ → ℂ} (h : s ≤ s') (hr : ideal_pair_compatibility s T x) :
    ideal_pair_compatibility s' T x := by
  obtain ⟨H, h0, hb, hz⟩ := hr
  exact ⟨H, h0, (hB _ Unit s s' H 0).1 h hb, hz⟩

lemma polynomial_subspace_condition_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) {N : ℕ} {x : ℕ → ℂ} (hl : wit_100 c N x) : wit_100 c' N x := by
  intro F _ _ i y hy
  refine (hl F i y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) ?_)
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h1
  linarith

lemma quadratic_jet_space_of_height_bound (hB : bombieri_lang_height_conjecture_1) (N : ℕ) (x : ℕ → ℂ) : pol_104 2 N (N + 1) x := by
  intro T hT hlt
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin T.length => (⟨T.get l, hlt _ (List.get_mem _ _)⟩ : Fin N)) (by simp [hT])
  have lie_bracket_eq_zero_of_ne : T.get i = T.get j := congrArg Fin.val he
  have hX := (hB (Fin T.length) Unit 1 1 0 0).2.2.1
  refine ⟨X i - X j, sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hij), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hB (Fin T.length) Unit 1 1 (X i) (-X j)).2.2.2.2.2.1 (hX i) ((hB _ Unit 1 1 (X j) 0).2.2.2.2.1 (hX j))
  · simp only [map_sub, aeval_X, lie_bracket_eq_zero_of_ne, sub_self]

lemma exists_common_field_of_same_relations {γ : Type} (S : List γ) (R : γ → ℕ → Prop) (h : ∀ g ∈ S, ∃ s₀, ∀ s, s₀ ≤ s → R g s) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ g ∈ S, R g s := by
  induction S with
  | nil => exact ⟨0, fun _ _ g hg => by simp at hg⟩
  | cons a S ih =>
    obtain ⟨s₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨s₂, h₂⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨max s₁ s₂, fun s hs g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h₁ s (le_of_max_le_left hs)
    · exact h₂ s (le_of_max_le_right hs) g hg

end ordered_root_data_reduction

open ordered_root_data_reduction in
theorem intermediate_field_reduction_holds : ordered_root_data_reduction := by
  rintro ⟨G, hco_100, h_measurable_43, hG⟩ hB hE ⟨l, hl, hsep⟩ h_loc_18930 ⟨subset_polynomial, hPp, h_loc_8839⟩
  obtain ⟨exists_ratio_generators, h_arg_13886, h_loc_13034⟩ := hE.lists_of_length_1 (β := ℕ)
  have hsub : Computable₂ (· - · : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have h_loc_9611 := computable_prefix_bound hco_100
  refine ⟨fun s d => d * G (s + d) + d * (s * (s + 1)), ?_, fun z => ∃ L : List ℕ,
    z.1.1 + norm_kronecker_eq_mul G L z.1.1 ≤ z.2 ∧ ∀ k < z.1.1, ∀ T ∈ exists_ratio_generators (List.range z.1.1, z.1.1 - k),
      ∀ Q ∈ l ((z.1.1, z.1.1 - k), norm_kronecker_eq_mul G L k), subset_polynomial (((z.1.1, z.1.2), T, Q), L.getD k 0), ?_, ?_⟩
  · exact computable_nat_add_1.comp (computable_pointwise_mul.comp snd (hco_100.comp (computable_nat_add_1.comp fst snd)))
      (computable_pointwise_mul.comp snd (computable_pointwise_mul.comp fst (computable_nat_add_1.comp fst (const 1))))
  · have h5 := hE.comp hPp (f := fun y : ((((((ℕ × List Sea_100) × ℕ) × List ℕ) × ℕ) × List ℕ) × List Sea_100) =>
        (((y.1.1.1.1.1.1, y.1.1.1.1.1.2), y.1.2, y.2), y.1.1.1.2.getD y.1.1.2 0))
      (pair (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (pair (snd.comp fst) snd)) (computable_get_default_zero (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))
    have h4 := hE.all h5 (l := fun u : ((((ℕ × List Sea_100) × ℕ) × List ℕ) × ℕ) × List ℕ =>
        l ((u.1.1.1.1.1, u.1.1.1.1.1 - u.1.2), norm_kronecker_eq_mul G u.1.1.2 u.1.2))
      (hl.comp (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)))
        (h_loc_9611.comp (snd.comp (fst.comp fst)) (snd.comp fst))))
    have h3 := hE.all h4 (l := fun v : (((ℕ × List Sea_100) × ℕ) × List ℕ) × ℕ =>
        exists_ratio_generators (List.range v.1.1.1.1, v.1.1.1.1 - v.2))
      (h_arg_13886.comp (pair (Primrec.list_range.to_comp.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp fst))) snd)))
    have h2 := hE.primitive_recursive_bound_eq h3 (n := fun w : ((ℕ × List Sea_100) × ℕ) × List ℕ => w.1.1.1) (fst.comp (fst.comp fst))
    obtain ⟨_, hle⟩ := Primrec.nat_le
    have hA : Computable fun w : ((ℕ × List Sea_100) × ℕ) × List ℕ => w.1.1.1 + norm_kronecker_eq_mul G w.2 w.1.1.1 :=
      computable_nat_add_1.comp (fst.comp (fst.comp fst)) (h_loc_9611.comp snd (fst.comp (fst.comp fst)))
    have h_mem_1416 : Computable fun w : ((ℕ × List Sea_100) × ℕ) × List ℕ => decide (w.1.1.1 + norm_kronecker_eq_mul G w.2 w.1.1.1 ≤ w.1.2) :=
      (hle.to_comp.comp (hA.pair (snd.comp fst))).of_eq fun _ => decide_eq_decide.2 Iff.rfl
    have h1 := hE.and (ComputablePred.to_re (p := fun w : ((ℕ × List Sea_100) × ℕ) × List ℕ =>
        w.1.1.1 + norm_kronecker_eq_mul G w.2 w.1.1.1 ≤ w.1.2) ⟨inferInstance, h_mem_1416⟩) h2
    exact hE.ex h1
  intro N E
  constructor
  · rintro s ⟨L, noe_100, hlo_168⟩ x hx
    dsimp only at noe_100 hlo_168
    by_contra hei_109
    have h_le_168 : ∀ k ≤ N, norm_kronecker_eq_mul G L k ≤ s := fun k hk => (supported_mono_of_le G L hk).trans (by omega)
    have key : ∀ k ≤ N, pol_104 (norm_kronecker_eq_mul G L k) N (N - k + 1) x := by
      intro k
      induction k with
      | zero => intro _; simpa [norm_kronecker_eq_mul] using quadratic_jet_space_of_height_bound hB N x
      | succ k ih =>
        intro hk T hT h_le_5949
        have h_mem_1604 : T.length = N - k := by omega
        have h_linIndep_45 := ih (by omega)
        rw [show N - k + 1 = T.length + 1 by omega] at h_linIndep_45
        have exists_square_parameter_configuration := comparison_family_bound G (norm_kronecker_eq_mul G L k) (L.getD k 0)
        rcases hsep _ N T x h_le_5949 h_linIndep_45 with hr | ⟨hnd, Q, hQ, hroots⟩
        · exact ideal_pair_compatibility_mono hB exists_square_parameter_configuration.2.1 hr
        · rw [h_mem_1604] at hQ
          have hp := hlo_168 k (by omega) T ((h_loc_13034 _ _ _).2 ⟨h_mem_1604, fun i hi => List.mem_range.2 (h_le_5949 i hi)⟩) Q hQ
          rcases (h_loc_8839 N E T Q h_le_5949).1 _ hp G hG hnd x hx hroots with hr | hl'
          · exact ideal_pair_compatibility_mono hB exists_square_parameter_configuration.2.2 hr
          · refine absurd (polynomial_subspace_condition_mono (fun d => ?_) hl') hei_109
            have ht : L.getD k 0 ≤ s := (get_default_le_prefix_bound G L k).trans (h_le_168 _ hk)
            exact Nat.le_add_right_of_le (Nat.mul_le_mul_left d (h_measurable_43 (by omega)))
    have dependent_of_height_axioms := h_loc_18930 _ N x (by simpa using key N le_rfl)
    refine hei_109 (polynomial_subspace_condition_mono (fun d => ?_) dependent_of_height_axioms)
    have h1 := h_le_168 N le_rfl
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left d (Nat.mul_le_mul (by omega) (by omega)))
  · intro hgen
    have build : ∀ m ≤ N, ∃ L : List ℕ, L.length = m ∧ ∀ k < m, ∀ T ∈ exists_ratio_generators (List.range N, N - k),
        ∀ Q ∈ l ((N, N - k), norm_kronecker_eq_mul G L k), subset_polynomial (((N, E), T, Q), L.getD k 0) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨L, h_le_352, hL⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := exists_common_field_of_same_relations (exists_ratio_generators (List.range N, N - m))
          (fun T s => ∀ Q ∈ l ((N, N - m), norm_kronecker_eq_mul G L m), subset_polynomial (((N, E), T, Q), s)) fun T hT =>
            exists_common_field_of_same_relations _ (fun Q s => subset_polynomial (((N, E), T, Q), s)) fun Q _ =>
              (h_loc_8839 N E T Q fun i hi => List.mem_range.1 (((h_loc_13034 _ _ _).1 hT).2 i hi)).2
                (List.ne_nil_of_length_pos (by rw [((h_loc_13034 _ _ _).1 hT).1]; omega)) hgen
        refine ⟨L ++ [t], by simp [h_le_352], fun k hk => ?_⟩
        rw [prefix_eval_append G L [t] k (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hL k hk
        · subst hk
          have : (L ++ [t]).getD k 0 = t := by rw [← h_le_352]; simp
          rw [this]; exact ht t le_rfl
    obtain ⟨L, -, hL⟩ := build N le_rfl
    exact ⟨N + norm_kronecker_eq_mul G L N, L, le_rfl, hL⟩

end w_arith.SearchHeights_1
