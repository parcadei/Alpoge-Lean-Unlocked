import P.PolynomialSizeBounds_M30886
import P.HeightMulLe_M06796
import P.MemBinaryPadicWeightFiltrationOfLe_M92991

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses
  w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.is_adapted_family (specialize CompatiblePolynomialPresentation IndependentTriple pol_104)
open w_arith.V.EffectiveForm_1 (Bounded_1 quot_of_size_height_bound)
open AbcStatement_1 (ht)
open Fintype (card)

private theorem abc_height_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem log_residue_norm_le_bound {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : log_residue_norm x ≤
    lie_hom_of_commutator x := by
  have h := ((w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold log_residue_norm
  rw [div_le_iff₀ hd]
  linarith

private theorem eval_nested_rename {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ)
    (P : MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ) :
    eval_nested_mv_polynomial c x (rename (exists_realization_with_prescribed_basis j) P) = eval_nested_mv_polynomial c
        (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl

theorem arithmetic_coordinate_estimate (local_log_height : number_field_extension_condition_5) (denominator : logarithmic_height_finite_place_condition)
    (exists_bihomogeneous_coordinates : EffectiveForm_1.bombieri_lang_height_conjecture_1)
    {rational_matrix_algebra_extension_condition linear_independent_and_pow_smul_mem_span ConvexEquivariantParametrization : ℕ → ℕ} (input : weighted_specialization_condition rational_matrix_algebra_extension_condition) (formula : failure_of_uniform_witt_admissibility linear_independent_and_pow_smul_mem_span)
    (merge : ExplicitInequalities_1.place_selection_height_inequality ConvexEquivariantParametrization)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
        [Fintype κ]
    [Nonempty μ] (𝒜 : Int_103 γ ι ζ φ μ κ) (n k len h_loc_384 g₀ growth_coordinate_locus period_pair_function B B' H : ℕ) (P : ℝ) (pro_100 : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    (num : μ → pol_104 ζ φ → MvPolynomial (Option γ ⊕ IndependentTriple ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.witt_generator_condition p n k len pro_100 c)
    (hpres : ∀ j, CompatiblePolynomialPresentation (𝒜.exists_ring_model_of_galois_rat_func j) (n * k) 0 (den j) (cof j) (num j))
    (h_loc_17569 : ∀ (R : Type) [CommRing R] (c' : Option γ → R)
        (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
          (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, eval_nested_mv_polynomial c' x (ρ' i) = (c' none * x (.inl none)) ^ h_loc_384 * eval_nested_mv_polynomial c t (𝒜.ρ i))
    (h_loc_6318 : n + k + card φ + card μ ≤ h_loc_384) (h_arg_6854 : 𝒜.Pol_100 h_loc_384)
    (h_arg_2828 : ∀ j, Bounded_1 h_loc_384 (den j) ∧ Bounded_1 h_loc_384 (cof j) ∧ ∀ l, Bounded_1 h_loc_384 (num j l))
    (h_ne_zero_631 : rational_matrix_algebra_extension_condition h_loc_384 ≤ growth_coordinate_locus)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card
        (μ × pol_104 ζ φ) + card κ ≤ period_pair_function)
    (hyg : period_pair_function ≤ growth_coordinate_locus) (hden : Bounded_1 growth_coordinate_locus (∏ j, rename (exists_realization_with_prescribed_basis j) (den j)))
    (hnum : ∀ l : μ × pol_104 ζ φ, Bounded_1 growth_coordinate_locus
      (rename (exists_realization_with_prescribed_basis l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (exists_realization_with_prescribed_basis j) (den j)))
    (h_loc_21028 : ∀ i, Bounded_1 growth_coordinate_locus (ρ' i)) (hB : linear_independent_and_pow_smul_mem_span period_pair_function = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * ConvexEquivariantParametrization g₀ + 4 ≤ growth_coordinate_locus)
    (h_le_3510 : k < growth_coordinate_locus) (h_mem_209 : card γ + 2 ≤ growth_coordinate_locus) (h_le_2284 : card ι * k + 2 ≤ growth_coordinate_locus) (hBB' : B ≤ B')
    (hP : 3 * ((growth_coordinate_locus : ℝ) + 2) ^ B ≤ P)
    (h_le_2133 : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → eval_nested_mv_polynomial c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (eval_nested_mv_polynomial c t (𝒜.z j f i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (eval_nested_mv_polynomial c t (𝒜.β j f) / eval_nested_mv_polynomial c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
        (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (RelativeForm_1.height_1 c + number_field_bound B' F) ≤ J →
          (∀ l, ht (t l) ≤ k * J) →
      eval_nested_mv_polynomial c t 𝒜.D ≠ 0 → (∀ j f, eval_nested_mv_polynomial c t (𝒜.β j f) ≠ 0) → (∀ i, eval_nested_mv_polynomial c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (eval_nested_mv_polynomial c t (𝒜.z j (a j w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (eval_nested_mv_polynomial c t (𝒜.z j (b j w) i) / eval_nested_mv_polynomial c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        place_selection_height (fun f => eval_nested_mv_polynomial c t (𝒜.β (pro_100 i) f) / eval_nested_mv_polynomial c t 𝒜.D) (a (pro_100 i))
            (b (pro_100 i)) := by
  classical
  subst hB
  obtain ⟨N, h_loc_18399, h_le_2714⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b blo_104 h_loc_16547 hD hβ hρ hinf hfin horder
  have house := w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6
  have h_loc_18220 : ∀ x : 𝓞 F, 0 ≤ lie_hom_of_commutator x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have eva_108 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ number_field_bound B' F := ((local_log_height F).2 B').1
  have hfE : logarithmic_field_height F ≤ number_field_bound B' F := by
    rw [← (local_log_height F).1]; exact ((local_log_height F).2 1).2.2 _ (hB1.trans hBB')
  have h_le_4689 : 1 ≤ logarithmic_field_height F := by rw [← (local_log_height F).1]; exact ((local_log_height F).2 1).1
  have hsB : number_field_bound (linear_independent_and_pow_smul_mem_span period_pair_function) F ≤ number_field_bound B' F := ((local_log_height F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((growth_coordinate_locus : ℝ) + 2) ^ linear_independent_and_pow_smul_mem_span period_pair_function := ⟨_, rfl⟩
  have h_loc_14473 : (0 : ℝ) ≤ growth_coordinate_locus := Nat.cast_nonneg growth_coordinate_locus
  have h_loc_4582 : (growth_coordinate_locus : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have h_ne_zero_368 : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ growth_coordinate_locus := by
    have : 4 * N + 4 ≤ growth_coordinate_locus := by omega
    exact_mod_cast this
  have h_loc_544 : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => abc_height_nonneg _
  have h_loc_6867 : RelativeForm_1.height_1 c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (RelativeForm_1.height_1 c + number_field_bound B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) blo_104
  have hQs : 2 * number_field_bound B' F ≤ Q * number_field_bound B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_loc_6632 : 2 * RelativeForm_1.height_1 c ≤ Q * RelativeForm_1.height_1 c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have h_loc_16021 : 0 < J := by linarith
  have h_le_7271 : logarithmic_field_height F ≤ J := by linarith
  have h_le_6457 : Q * (∑ x, ht (c x) + 2 * logarithmic_field_height F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * RelativeForm_1.height_1 c :=
      mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_368.le
    have h2 : Q * logarithmic_field_height F ≤ Q * number_field_bound B' F := mul_le_mul_of_nonneg_left hfE h_ne_zero_368.le
    linarith
  have h_le_2993 : Q * number_field_bound (linear_independent_and_pow_smul_mem_span period_pair_function) F ≤ J := by
    have h1 : Q * number_field_bound (linear_independent_and_pow_smul_mem_span period_pair_function) F ≤ Q * number_field_bound B' F := mul_le_mul_of_nonneg_left hsB h_ne_zero_368.le
    linarith
  have height_ratio_le : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' h_ne_zero_368]; exact h
  have h_le_4880 : ∑ x, ht (c x) + 2 * logarithmic_field_height F ≤ 1 / Q * J := height_ratio_le _ h_le_6457
  have h_loc_7048 : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => abc_height_nonneg (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * logarithmic_field_height F ≤ growth_coordinate_locus * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ h_ne_zero_368]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) h_loc_16021.le
      linarith
    have h2 : 1 * J ≤ growth_coordinate_locus * J := mul_le_mul_of_nonneg_right (by linarith) h_loc_16021.le
    linarith
  have h12 : 12 * (N * logarithmic_field_height F) ≤ J := by
    have h1 : 4 * (N : ℝ) * logarithmic_field_height F ≤ Q * logarithmic_field_height F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * logarithmic_field_height F ≤ Q * number_field_bound B' F := mul_le_mul_of_nonneg_left hfE h_ne_zero_368.le
    linarith
  have h_loc_8441 : (N : ℝ) * J ≤ growth_coordinate_locus * J := mul_le_mul_of_nonneg_right (by linarith) h_loc_16021.le
  have h_loc_14347 : 1 / (growth_coordinate_locus : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) h_loc_16021.le
  obtain ⟨com_124, derivation_expansion_with_integral_remainder, h_arg_13335, h_arg_12161, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, matrix_condition_of_principal_part, h_loc_1803, h_arg_13513, field_condition_of_dehomogenization_1⟩ := denominator F ι Finset.univ t
  have h_loc_9423 : ∑ l ∈ Finset.univ, ht (t l) + 2 * logarithmic_field_height F ≤ growth_coordinate_locus * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => h_loc_16547 l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_loc_11559 : (card ι : ℝ) * k + 2 ≤ growth_coordinate_locus := by exact_mod_cast h_le_2284
    have h1 := mul_le_mul_of_nonneg_right h_loc_11559 h_loc_16021.le
    linarith
  obtain ⟨hz, h_le_8096⟩ := h_le_2133 F J c t hJ1 h_loc_7048 h_loc_16547 hD
  have hm := fun j : μ => h_le_2714 F J (fun f i => eval_nested_mv_polynomial c t (𝒜.z j f i) / eval_nested_mv_polynomial c t 𝒜.D)
    (fun f => eval_nested_mv_polynomial c t (𝒜.β j f) / eval_nested_mv_polynomial c t 𝒜.D) (a j) (b j) h_le_7271 (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, h_le_8096 j f⟩) (hfin j) (hinf j)
  choose nn ww analytic_jet_coordinates gg period_block_projection intertwining_condition h_arg_554 h_arg_12036 h_arg_1092 h_le_2117 using hm
  have h_loc_5653 : ∀ j, 0 ≤ h_arg_12036 j ∧ 0 ≤ h_arg_1092 j := fun j => by
    obtain ⟨h_loc_16518, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := h_le_2117 j
    obtain ⟨pair_eq_code_of_equality, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(h_loc_18220 _).trans (h_loc_16518 pair_eq_code_of_equality true).2.1, (h_loc_18220 _).trans (hyg pair_eq_code_of_equality).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim com_124 derivation_expansion_with_integral_remainder
  let adjoint_conjugate_bracket_coordinates : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt matrix_condition_of_principal_part)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then analytic_jet_coordinates q.1 r.1 else if r.2 =
            3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then period_block_projection q.1 else intertwining_condition q.1) q.2))
    (fun l => l.2.elim (h_arg_554 l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × pol_104 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (growth_coordinate_locus : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then h_arg_1092 q.1 / J else if r.2 = 3 then (growth_coordinate_locus : ℝ) else h_arg_12036 q.1 / J)
        (fun r => if r = 0 then (growth_coordinate_locus : ℝ) else lie_hom_of_commutator (intertwining_condition q.1) / J) q.2))
    (fun l => l.2.elim (growth_coordinate_locus : ℝ) fun _ => h_arg_12036 l.1 / J)
  let xj : μ → IndependentTriple ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => adjoint_conjugate_bracket_coordinates (.inl (.inl o))) fun v => adjoint_conjugate_bracket_coordinates (.inl (.inr (j, v)))
  have hlo_102 : ∀ j P, eval_nested_mv_polynomial cs (adjoint_conjugate_bracket_coordinates ∘ Sum.inl) (rename (exists_realization_with_prescribed_basis j) P) = eval_nested_mv_polynomial cs (xj j) P :=
    fun j P => eval_nested_rename cs _ j P
  have extended_function_family : ∀ j, eval_nested_mv_polynomial cs (xj j) (den j) ≠ 0 ∧
      ∀ o, eval_nested_mv_polynomial cs (xj j) (den j) * adjoint_conjugate_bracket_coordinates (.inr (j, o)) = eval_nested_mv_polynomial cs (xj j) (num j o) := by
    intro j
    obtain ⟨h_loc_16518, hyg, h_lt_461, h_arg_14643, h_loc_10578, h_le_3004, first_period_eq, h_loc_13404, h_loc_12434, hS0, local_valuation_transfer_of_variable_family, hnorm⟩ := h_le_2117 j
    have hxd : ∀ f s, xj j (IndependentTriple.exists_denominator_of_polynomial_relation f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = analytic_jet_coordinates j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (field_condition_of_dehomogenization_1 l (Finset.mem_univ _)).1)
      (by simp [eval_polynomial_mv_polynomial, Int_103.exists_ring_model_of_galois_rat_func])
    simp only [Int_103.exists_ring_model_of_galois_rat_func, eval_polynomial_mv_polynomial, Polynomial.eval₂_C] at hP
    obtain ⟨h_arg_3665, -, h_arg_4236⟩ := hP
    have h_loc_8291 := fun r s => w_arith.V.is_adapted_family.analytic_image_condition_3.triple_coordinate_term_eq_sum (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (eval_nested_mv_polynomial c t 𝒜.D) (fun f => eval_nested_mv_polynomial c t (𝒜.β j f)) hD
          (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (IndependentTriple.exists_denominator_of_polynomial_relation f true)) ^ (n * k) /
          (eval_nested_mv_polynomial c t (𝒜.β j f) / eval_nested_mv_polynomial c t 𝒜.D) =
        ∑ f, (analytic_jet_coordinates j f : F) * nn j f true ^ (n * k) / (eval_nested_mv_polynomial c t (𝒜.β j f) / eval_nested_mv_polynomial c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have root_relations : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (IndependentTriple.exists_denominator_of_polynomial_relation f false)) ^ (n * k) /
          (eval_nested_mv_polynomial c t (𝒜.β j f) / eval_nested_mv_polynomial c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (eval_nested_mv_polynomial c t (𝒜.β j f) / eval_nested_mv_polynomial c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have height_bound_prod : ∏ f, eval_nested_mv_polynomial c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine h_arg_3665.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f =>
          isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (eva_108 h_arg_13335)
      · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_1803)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (eva_108 (h_loc_16518 f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (eva_108 h_loc_10578)
        · exact isUnit_iff_ne_zero.mpr (eva_108 first_period_eq)
      · rw [h_loc_8291, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero height_bound_prod hS0)
    have hden : algebraMap (𝓞 F) F (eval_nested_mv_polynomial cs (xj j) (den j)) =
        eval_nested_mv_polynomial (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))
            (den j) :=
      w_arith.V.is_adapted_family.analytic_image_condition_3.algebra_map_eval_nested_mv_polynomial _ _ _
    have hrel := (h_arg_4236 hunit (fun l => algebraMap (𝓞 F) F (adjoint_conjugate_bracket_coordinates (.inr (j, l))))).mpr
        ⟨fun f s i => by
        change eval_nested_mv_polynomial c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (eval_nested_mv_polynomial c t (𝒜.z j f i) / eval_nested_mv_polynomial c t 𝒜.D) := ((h_loc_16518 f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [h_loc_8291, h_loc_8291, hS, root_relations]
        change algebraMap (𝓞 F) F (intertwining_condition j) * _ =
          algebraMap (𝓞 F) F (period_block_projection j) * (_ + algebraMap (𝓞 F) F (h_arg_554 j) * _)
        linear_combination (∏ f, eval_nested_mv_polynomial c t (𝒜.β j f)) * local_valuation_transfer_of_variable_family⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, w_arith.V.is_adapted_family.analytic_image_condition_3.algebra_map_eval_nested_mv_polynomial]
    exact hrel o
  have exists_ad_nilpotent_eigenvector_of_row_pairings : IntegralCoordinateHeightBounds (∏ j, rename (exists_realization_with_prescribed_basis j) (den j))
      (fun l : μ × pol_104 ζ φ => rename (exists_realization_with_prescribed_basis l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (exists_realization_with_prescribed_basis j) (den j)) growth_coordinate_locus (linear_independent_and_pow_smul_mem_span period_pair_function) (1 / ((growth_coordinate_locus : ℝ) + 2) ^ linear_independent_and_pow_smul_mem_span period_pair_function) J cs adjoint_conjugate_bracket_coordinates τ com_124 := by
    rw [← hQ]
    refine ⟨height_ratio_le _ h_le_2993, ?_, ?_, ?_, ?_, ⟨h_arg_13335, (log_residue_norm_le_bound com_124).trans (h_arg_12161.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact h_arg_12161.trans h_le_4880
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_le_4880
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨h_arg_13513.trans h_loc_9423, le_rfl⟩
        | some l => exact ⟨(field_condition_of_dehomogenization_1 l (Finset.mem_univ _)).2.trans h_loc_9423, le_rfl⟩
      · obtain ⟨h_loc_16518, hyg, h_lt_461, h_arg_14643, -⟩ := h_le_2117 j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (nn j f false) ≤ h_arg_12036 j / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f false).2.1
          · change h_arg_12036 j / J ≤ growth_coordinate_locus
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_8441
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (nn j f true) ≤ h_arg_12036 j / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (h_loc_16518 f true).2.1
          · change h_arg_12036 j / J ≤ growth_coordinate_locus
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_8441
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (analytic_jet_coordinates j f) ≤ h_arg_1092 j / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact (hyg f).1
          · change h_arg_1092 j / J ≤ growth_coordinate_locus
            rw [div_le_iff₀ h_loc_16021]; exact h_arg_14643.trans h_loc_8441
        · refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator (gg j f) ≤ growth_coordinate_locus * J
          exact (hyg f).2.trans h_loc_8441
      · obtain ⟨-, -, -, -, -, h_le_3004, -, h_loc_13404, -⟩ := h_le_2117 j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator (period_block_projection j) ≤ growth_coordinate_locus * J
          exact h_le_3004.trans h_loc_8441
        · refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (intertwining_condition j) ≤ lie_hom_of_commutator (intertwining_condition j) / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']
          · change lie_hom_of_commutator (intertwining_condition j) / J ≤ growth_coordinate_locus
            rw [div_le_iff₀ h_loc_16021]
            exact (h_loc_13404.trans (mul_le_mul_of_nonneg_left h_le_7271 (Nat.cast_nonneg N))).trans h_loc_8441
      · obtain ⟨h_loc_16518, -, h_lt_461, -, -, -, -, -, h_loc_12434, -⟩ := h_le_2117 j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change lie_hom_of_commutator (h_arg_554 j) ≤ growth_coordinate_locus * J
          exact h_loc_12434.trans h_loc_8441
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change lie_hom_of_commutator (ww j f s i) ≤ h_arg_12036 j / J * J
            rw [div_mul_cancel₀ _ h_loc_16021.ne']; exact ((h_loc_16518 f s).2.2 i).2
          · change h_arg_12036 j / J ≤ growth_coordinate_locus
            rw [div_le_iff₀ h_loc_16021]; exact h_lt_461.trans h_loc_8441
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [hlo_102]; exact (extended_function_family j).1
    · rintro ⟨j, o⟩
      change eval_nested_mv_polynomial cs (adjoint_conjugate_bracket_coordinates ∘ Sum.inl) (∏ j, rename (exists_realization_with_prescribed_basis j) (den j)) * adjoint_conjugate_bracket_coordinates (.inr (j, o)) =
        eval_nested_mv_polynomial cs (adjoint_conjugate_bracket_coordinates ∘ Sum.inl) (rename (exists_realization_with_prescribed_basis j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (exists_realization_with_prescribed_basis j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [hlo_102]
      rw [mul_right_comm, (extended_function_family j).2 o]
  have h_loc_4896 : ∀ i, eval_nested_mv_polynomial cs (adjoint_conjugate_bracket_coordinates ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := h_loc_17569 F (fun g => algebraMap (𝓞 F) F (cs g))
        (fun l => algebraMap (𝓞 F) F ((adjoint_conjugate_bracket_coordinates ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (field_condition_of_dehomogenization_1 l (Finset.mem_univ _)).1) i
    rw [w_arith.V.is_adapted_family.analytic_image_condition_3.algebra_map_eval_nested_mv_polynomial, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ lie_hom_of_commutator (intertwining_condition (pro_100 i)) / J + h_arg_1092 (pro_100 i) / J + ((n * k : ℕ) : ℝ) *
      (h_arg_12036 (pro_100 i) / J) ∧
      (lie_hom_of_commutator (intertwining_condition (pro_100 i)) / J + h_arg_1092 (pro_100 i) / J + ((n * k : ℕ) : ℝ) * (h_arg_12036 (pro_100 i) / J) + 1 / growth_coordinate_locus) * J ≤
        log_residue_norm (adjoint_conjugate_bracket_coordinates (.inl (.inr (pro_100 i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, h_loc_13404, -, -, -, hnorm⟩ := h_le_2117 (pro_100 i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (h_loc_18220 _) h_loc_16021.le) (div_nonneg (h_loc_5653 _).2 h_loc_16021.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (h_loc_5653 _).1 h_loc_16021.le)), ?_⟩
    change _ ≤ log_residue_norm (period_block_projection (pro_100 i))
    have finite_criterion_of_specialization : J ≤ place_selection_height (fun f => eval_nested_mv_polynomial c t (𝒜.β (pro_100 i) f) / eval_nested_mv_polynomial c t 𝒜.D) (a (pro_100 i))
        (b (pro_100 i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ has_matrix_derivative_at_ratio]; linarith only [horder i hi]
    have expand : (lie_hom_of_commutator (intertwining_condition (pro_100 i)) / J + h_arg_1092 (pro_100 i) / J + ((n * k : ℕ) : ℝ) *
        (h_arg_12036 (pro_100 i) / J) + 1 / growth_coordinate_locus) * J =
        lie_hom_of_commutator (intertwining_condition (pro_100 i)) + h_arg_1092 (pro_100 i) + ((n * k : ℕ) : ℝ) * h_arg_12036 (pro_100 i) + 1 / growth_coordinate_locus * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ h_loc_16021.ne', div_mul_cancel₀ _ h_loc_16021.ne',
          mul_assoc,
        div_mul_cancel₀ _ h_loc_16021.ne']
    refine expand.trans_le ?_
    have h1 : h_arg_1092 (pro_100 i) + ((n * k : ℕ) : ℝ) * h_arg_12036 (pro_100 i) + J - N * logarithmic_field_height F ≤
        log_residue_norm (period_block_projection (pro_100 i)) := by
      linarith only [hnorm, finite_criterion_of_specialization]
    linarith only [h1, h_loc_13404, h12, h_loc_14347, h_loc_16021]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × pol_104 ζ φ) κ _ _ ρ'
    (fun a => .inr (pro_100 a, .inr 0)) n len period_pair_function growth_coordinate_locus hn hyL hyg hden hnum h_loc_21028 F J
    (fun a => lie_hom_of_commutator (intertwining_condition (pro_100 a)) / J + h_arg_1092 (pro_100 a) / J + ((n * k : ℕ) : ℝ) * (h_arg_12036 (pro_100 a) / J)) cs adjoint_conjugate_bracket_coordinates
        τ com_124 exists_ad_nilpotent_eigenvector_of_row_pairings
    h_loc_4896 hγ ?_
  intro p _ s hp hsN
  have hu : s com_124 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have h_loc_17032 : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g)) := fun g => by
    change s (derivation_expansion_with_integral_remainder g) = s com_124 * (↑hsN.unit⁻¹ * s (derivation_expansion_with_integral_remainder g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len h_loc_384 pro_100 den cof num ρ' hn hpres h_loc_6318 h_arg_6854 h_arg_2828 h_loc_17569 p
      (s ∘ cs) _ h_loc_17032
    (hchain p (h_le_3510.trans hp) _) τ (fun j => h_arg_12036 j / J) (fun j => h_arg_1092 j / J)
    (fun j => ⟨div_nonneg (h_loc_5653 j).1 h_loc_16021.le, fun f =>
        ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    growth_coordinate_locus h_ne_zero_631

end w_arith.FixedDegree_1
