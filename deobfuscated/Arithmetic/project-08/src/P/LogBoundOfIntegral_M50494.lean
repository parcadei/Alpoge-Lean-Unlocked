module
public import P.DedekindIntegralityCondition_M09629
import P.MajorantIterateMono_M46627
import P.FgAdjoinAndIsTranscendenceBasis_M53655

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel
open log_bound_of_integrality

theorem log_bound_of_integral : log_bound_of_integrality := by
  intro com_102 hlo_136 G G' hlift hrep hlo_122 hcover h_loc_3813 N Q err hlo_133 F K _ _ _ _ P t₀ y₀ g g' hK hgen orbit_height exists_weighted_homogeneous_monic_relation
    hgg' hQ
  classical
  have hG := hlift.1
  set H := height_1 P with h_arg_11003
  have h_ne_zero_173 : 0 ≤ H := binary_height_nonneg P
  set e := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with he
  have he0 : 0 ≤ e := le_max_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨𝓑, P₁, y₁, log_height_le_of_size_bound, h_arg_2022, h_arg_14245⟩ := hlo_122 F K P t₀ y₀ g H hK orbit_height exists_weighted_homogeneous_monic_relation le_rfl
  set g₁ := G g
  set H₁ : ℝ := G g * (1 + H)
  obtain ⟨Ξ, S, hcard, h_loc_23822, hS, hloc⟩ := hcover F K 𝓑 P₁ y₁ g₁ H₁ log_height_le_of_size_bound
  set g₂ := G g₁
  set H₂ : ℝ := G g₁ * (1 + H₁)
  set g₃ := G g₂
  set H₃ : ℝ := G g₂ * (1 + H₂)
  set g₄ := G g₃
  set H₄ : ℝ := G g₃ * (1 + H₃)
  set chart_repr_eventually_eq_comp := g₃ + 4 * g₂ + 1
  have hH₁ : 0 ≤ H₁ := by positivity
  have hH₂ : H₁ ≤ H₂ := le_scaled_one_add hH₁ (one_le_prime_power_window_1 hG g₁)
  have h_le_3335 : H₂ ≤ H₃ := le_scaled_one_add (hH₁.trans hH₂) (one_le_prime_power_window_1 hG g₂)
  have h_le_4673 : H₃ ≤ H₄ := le_scaled_one_add ((hH₁.trans hH₂).trans h_le_3335) (one_le_prime_power_window_1 hG g₃)
  have h_le_1546 : g₁ ≤ g₂ := lem_100 hG g₁
  have h_le_3183 : g₂ ≤ g₃ := lem_100 hG g₂
  have h_le_738 : g₃ ≤ g₄ := lem_100 hG g₃
  have h_loc_4927 := log_height_le_of_size_bound.model
  have h_loc_9617 : 𝓑.D 𝓑.t = 1 := 𝓑.derivation_eq
  obtain ⟨-, h_arg_11669⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₂ H₂ h_loc_4927 h_loc_9617 (degree_le_mono log_height_le_of_size_bound.degree h_le_1546)
    (log_height_le_of_size_bound.height_le.trans hH₂)
  obtain ⟨-, h_arg_8073⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₃ H₃ h_loc_4927 h_loc_9617
    (degree_le_mono log_height_le_of_size_bound.degree (h_le_1546.trans h_le_3183)) ((log_height_le_of_size_bound.height_le.trans hH₂).trans h_le_3335)
  obtain ⟨h_arg_8669, h_arg_6298⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₄ H₄ h_loc_4927 h_loc_9617
    (degree_le_mono log_height_le_of_size_bound.degree ((h_le_1546.trans h_le_3183).trans h_le_738)) (((log_height_le_of_size_bound.height_le.trans hH₂).trans h_le_3335).trans h_le_4673)
  obtain ⟨hli, -, h_le_472, -, -⟩ := hlo_136 F K 𝓑
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) (hgen.trans h_le_472))
  set s₀ := 𝓑.s a₀
  set s₁ := 𝓑.s a₁
  set r := s₁ * s₀⁻¹ with hr
  have hs₀ : s₀ ≠ 0 := hli.ne_zero a₀
  have h_loc_7313 : 𝓑.D r ≠ 0 := derivation_ne_zero_of_transcendental hK 𝓑.D h_loc_9617 (transcendental_basis_ratio hK hli ha)
  have h_le_7911 : 2 * g₁ ≤ g₂ := (two_mul_add_one_le_prime_window hG g₁).trans' (Nat.le_succ _)
  have h_loc_10917 : ∀ a, SubmoduleLimitModel F 𝓑.t y₁ g₂ H₂ (𝓑.s a) := fun a => by
    have hd := log_height_le_of_size_bound.degree_le_card_standard_monomials a.1
    have := limit_model_mul_pow (hH₁) (log_height_le_of_size_bound.basis a.1).2 (a.2 : ℕ)
    exact submodule_limit_model_mono_1 this (by omega) hH₂
  have h_loc_2011 : SubmoduleLimitModel F 𝓑.t y₁ g₃ H₃ s₀⁻¹ :=
    (h_arg_11669 s₀ s₀ (h_loc_10917 a₀) (h_loc_10917 a₀)).1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have h_loc_19700 : SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ r :=
    (h_arg_8073 s₁ s₀⁻¹ (submodule_limit_model_mono_1 (h_loc_10917 a₁) h_le_3183 h_le_3335) h_loc_2011).1 _ (Or.inr (Or.inl rfl))
  have h_le_7481 : 1 ≤ g₄ := one_le_prime_power_window_1 hG g₃
  have h_le_3959 : 0 ≤ H₄ := ((hH₁.trans hH₂).trans h_le_3335).trans h_le_4673
  have h_loc_9611 : ∀ f, SubmoduleLimitModel F 𝓑.t y₁ g₁ H₁ f → SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ f := fun f hf =>
    submodule_limit_model_mono_1 hf ((h_le_1546.trans h_le_3183).trans h_le_738) ((hH₂.trans h_le_3335).trans h_le_4673)
  set Num_100 : Set (poi_100 F K) := {O | (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
    (∀ l, value_1 O (𝓑.ω l) ≠ 0 ∧ value_1 O (𝓑.dual l) ≠ 0) ∧
    (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (value_1 O 𝓑.t) ≠ 0 ∧ value_1 O s₀ ≠ 0 ∧
    ht (value_1 O 𝓑.t) ≤ G g₄ * (1 + H₄ + ht (value_1 O r)) ∧
    ∀ b, b = y₁ ∨ b = t₀ ∨ b = y₀ → ht (value_1 O b) ≤ G g₄ * (1 + H₄ + ht (value_1 O 𝓑.t))} with h_loc_21843
  set β : ℕ := G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 with hβ
  have h_loc_9509 : Num_100ᶜ.encard ≤ β := by
    have nor_101 : ∀ a, SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ a → a ≠ 0 → {O : poi_100 F K | value_1 O a = 0}.encard ≤ G g₄ :=
      fun a ha ha0 => (Set.encard_le_encard fun O hO => Or.inl hO).trans ((h_arg_6298 a a ha ha).2.1 ha0)
    have hc3 : ∀ a b, SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ a → SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ b → 𝓑.D a ≠ 0 →
        {O : poi_100 F K | (G g₄ : ℝ) * (1 + H₄ + ht (value_1 O a)) < ht (value_1 O b)}.encard ≤ G g₄ :=
      fun a b ha hb h_loc_21159 => (h_arg_6298 a b ha hb).2.2 h_loc_21159
    have h_loc_9019 : ∀ a, SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ (𝓑.s a) := fun a =>
      submodule_limit_model_mono_1 (h_loc_10917 a) (h_le_3183.trans h_le_738) (h_le_3335.trans h_le_4673)
    have exists_log_height_bound_of_monic : SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ 𝓑.t := limit_model_parameter h_le_7481 h_le_3959
    have h_loc_23522 : SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ y₁ := limit_model_generator h_le_7481 h_le_3959
    have h_loc_7755 : 𝓑.D 𝓑.t ≠ 0 := by rw [h_loc_9617]; exact one_ne_zero
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Basis.finiteDimensional_of_finite 𝓑.ω
    have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    have hm : 𝓑.m + 1 ≤ g₁ := by
      rw [← hrank, ← h_loc_4927.natDegree_eq]
      exact log_height_le_of_size_bound.degree.1
    set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hp
    have hp0 : p ≠ 0 := period_table_det_ne_zero 𝓑
    have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₁) := by
      refine (w_arith.tower_pairing_criterion.intermediate_field_polynomial_condition_54.nat_degree_det_le_card_mul _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
      exact w_arith.tower_pairing_criterion.intermediate_field_polynomial_condition_54.period_table_degree_le 𝓑 log_height_le_of_size_bound.degree_le_card_standard_monomials l l' 0
    have hroots : {O : poi_100 F K | p.eval (value_1 O 𝓑.t) = 0}.encard ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
      calc {O : poi_100 F K | p.eval (value_1 O 𝓑.t) = 0}.encard
          ≤ (⋃ c ∈ p.roots.toFinset, {O : poi_100 F K | value_1 O 𝓑.t = c}).encard := by
            refine Set.encard_le_encard fun O hO => ?_
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
            exact ⟨_, (mem_roots hp0).2 hO, rfl⟩
        _ ≤ ∑ c ∈ p.roots.toFinset, {O : poi_100 F K | value_1 O 𝓑.t = c}.encard :=
            Finset.set_encard_biUnion_le _ _
        _ ≤ ∑ c ∈ p.roots.toFinset, ((2 * (𝓑.m + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum fun c _ => by
            have := (com_102 F K).2 𝓑.t 𝓑.transcendental hfin c
            rwa [hrank] at this
        _ = (p.roots.toFinset.card * (2 * (𝓑.m + 1)) : ℕ) := by simp
        _ ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
            have := (Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hpdeg)
            exact_mod_cast Nat.mul_le_mul_right _ this
    have hbasis : ∀ l, SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ (𝓑.ω l) ∧ SubmoduleLimitModel F 𝓑.t y₁ g₄ H₄ (𝓑.dual l) := fun l =>
      ⟨h_loc_9611 _ (log_height_le_of_size_bound.basis l).1, h_loc_9611 _ (log_height_le_of_size_bound.basis l).2⟩
    have h_loc_968 : ∀ l, 𝓑.ω l ≠ 0 := fun l => 𝓑.ω.ne_zero l
    have h_ne_zero_611 : ∀ l, 𝓑.dual l ≠ 0 := fun l h => by
      have := 𝓑.trace_dual_basis_mul l l
      simp [h] at this
    have dedekind_valuation : (⋃ l, {O : poi_100 F K | value_1 O (𝓑.ω l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => nor_101 _ (hbasis l).1 (h_loc_968 l)).trans ?_
      simp
    have double_le_scaled_pow : (⋃ l, {O : poi_100 F K | value_1 O (𝓑.dual l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => nor_101 _ (hbasis l).2 (h_ne_zero_611 l)).trans ?_
      simp
    set vector_submodule_of_matrix := {O : poi_100 F K | ¬ (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
    set block_matrix_data := {O : poi_100 F K | p.eval (value_1 O 𝓑.t) = 0}
    set coordinate_norm_bound_1 := {O : poi_100 F K | value_1 O s₀ = 0}
    set differential_field_condition_1 := {O : poi_100 F K | (G g₄ : ℝ) * (1 + H₄ + ht (value_1 O r)) < ht (value_1 O 𝓑.t)}
    set C : K → Set (poi_100 F K) := fun b => {O | (G g₄ : ℝ) * (1 + H₄ + ht (value_1 O 𝓑.t)) < ht (value_1 O b)}
    have hsub : Num_100ᶜ ⊆ vector_submodule_of_matrix ∪ (⋃ l, {O : poi_100 F K | value_1 O (𝓑.ω l) = 0}) ∪
        (⋃ l, {O : poi_100 F K | value_1 O (𝓑.dual l) = 0}) ∪ block_matrix_data ∪ coordinate_norm_bound_1 ∪ differential_field_condition_1 ∪ C y₁ ∪ C t₀ ∪ C y₀ := by
      intro O hO
      by_contra hn
      apply hO
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, abv_100⟩, h7⟩, h_loc_9582⟩, h_loc_102⟩ := hn
      refine ⟨not_not.1 h1, fun l => ⟨h2 l, h3 l⟩, h4, h5, not_lt.1 abv_100, fun b hb => ?_⟩
      rcases hb with rfl | rfl | rfl
      · exact not_lt.1 h7
      · exact not_lt.1 h_loc_9582
      · exact not_lt.1 h_loc_102
    have key : ∀ (s t : Set (poi_100 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤ a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    have finite_prime_condition_of_max_valuation_diff := nor_101 s₀ (h_loc_9019 a₀) hs₀
    have integral_polynomial_hypothesis_of_aux_conditions := hc3 r 𝓑.t h_loc_19700 exists_log_height_bound_of_monic h_loc_7313
    have h_loc_14860 := hc3 𝓑.t y₁ exists_log_height_bound_of_monic h_loc_23522 h_loc_7755
    have differential_control_of_integrality := hc3 𝓑.t t₀ exists_log_height_bound_of_monic (h_loc_9611 _ h_arg_2022) h_loc_7755
    have field_condition_of_matrix_valuation := hc3 𝓑.t y₀ exists_log_height_bound_of_monic (h_loc_9611 _ h_arg_14245) h_loc_7755
    refine (Set.encard_le_encard hsub).trans ((key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ h_arg_8669 dedekind_valuation) double_le_scaled_pow) hroots) finite_prime_condition_of_max_valuation_diff) integral_polynomial_hypothesis_of_aux_conditions) h_loc_14860) differential_control_of_integrality) field_condition_of_matrix_valuation).trans ?_)
    have hA : (𝓑.m + 1) * G g₄ ≤ g₁ * G g₄ := Nat.mul_le_mul_right _ hm
    have hB : (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ 4 * g₁ ^ 3 := by
      calc (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ g₁ * (2 * g₁) * (2 * g₁) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ hm)
        _ = 4 * g₁ ^ 3 := by ring
    have h_loc_5274 : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (g₁ * G g₄) := by ring
    have hβ' : G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) + G g₄ +
        G g₄ + G g₄ + G g₄ + G g₄ ≤ β := by
      rw [hβ, h_loc_5274]
      omega
    exact_mod_cast hβ'
  set CountingScaleBounds : Set (poi_100 F K) := {O | G' g * (1 + H + e) < ht (value_1 O t₀) + ht (value_1 O y₀)} with h_loc_693
  by_contra h_loc_15676
  rw [not_le] at h_loc_15676
  set T := CountingScaleBounds ∩ Num_100 with hT
  have h_loc_18314 : G (chart_repr_eventually_eq_comp + N g') + β ≤ G' (g + N g') ∧ G chart_repr_eventually_eq_comp ≤ g' ∧ 64 * (1 + G (g₄ + chart_repr_eventually_eq_comp)) ^ 8 ≤ G' g := by
    have hle := lem_100 hG
    have h2 := two_mul_add_one_le_prime_window hG
    have hmono := hG.1
    have finite_prime_condition_of_max_valuation_diff : g₄ = G^[4] g := rfl
    have hgB : chart_repr_eventually_eq_comp ≤ g₄ := by
      have h3 : (g₃ + 2) ^ 2 ≤ (g₃ + 2) ^ (g₃ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := hG.2 g₃
      have h5 : g₂ ≤ g₃ := hle g₂
      have abv_100 : g₃ + 4 * g₂ + 1 ≤ (g₃ + 2) ^ 2 := by
        have h_loc_102 : (g₃ + 2) ^ 2 = g₃ * g₃ + 4 * g₃ + 4 := by ring
        have hlo_156 := Nat.le_mul_self g₃
        rw [h_loc_102]
        linarith
      change g₃ + 4 * g₂ + 1 ≤ G g₃
      omega
    have h_loc_565 : G (g₄ + chart_repr_eventually_eq_comp) ≤ G^[6] g := by
      have : g₄ + chart_repr_eventually_eq_comp ≤ G g₄ := by have := h2 g₄; omega
      change G (g₄ + chart_repr_eventually_eq_comp) ≤ G (G (G (G (G (G g)))))
      exact hmono this
    have h_le_6932 : 9 ≤ G (g₄ + chart_repr_eventually_eq_comp) := by
      have := window_ge_twenty_seven hG (b := g₄ + chart_repr_eventually_eq_comp) (by omega)
      omega
    have h_loc_21002 : ∀ b, G^[7] b ≤ G' b := fun b => (maj_100 hG b (by norm_num)).trans (hlift.2 b)
    refine ⟨?_, ?_, ?_⟩
    · set c := g + N g'
      have mem_bot_of_is_algebraic : g ≤ c := Nat.le_add_right _ _
      have finsupp_identity : chart_repr_eventually_eq_comp ≤ G^[4] c := hgB.trans ((hmono.iterate 4) mem_bot_of_is_algebraic)
      have polynomial_relations : N g' ≤ G^[4] c := (Nat.le_add_left _ _).trans (maj_100 hG c (Nat.zero_le 4))
      have hs : chart_repr_eventually_eq_comp + N g' ≤ G^[5] c := by
        have := h2 (G^[4] c)
        rw [Function.iterate_succ_apply']
        omega
      have intermediate_field_integrality_33 : G (chart_repr_eventually_eq_comp + N g') ≤ G^[6] c := by
        rw [Function.iterate_succ_apply']
        exact hmono hs
      have hβ : β ≤ G^[6] c := by
        have polynomial_bound_of_joint_filtration : 27 ≤ G g₄ := window_ge_twenty_seven hG (by have := window_ge_twenty_seven hG (b := g₃ + 1) (by omega); omega)
        have h_le_8062 : g₁ ≤ G g₄ := (hle _).trans ((hle _).trans ((hle _).trans (hle _)))
        have h_loc_14487 := twelve_mul_cube_le_pow (G g₄) (by omega)
        have real_log_identity := hG.2 (G g₄)
        have hb : β ≤ 12 * (G g₄) ^ 3 := by
          change G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 ≤ 12 * (G g₄) ^ 3
          have h7 : g₁ ^ 3 ≤ (G g₄) ^ 3 := Nat.pow_le_pow_left h_le_8062 3
          have h_loc_9582 : G g₄ * g₁ ≤ G g₄ * G g₄ := Nat.mul_le_mul_left _ h_le_8062
          have h_loc_102 : G g₄ * G g₄ ≤ G g₄ ^ 3 := by
            calc G g₄ * G g₄ = G g₄ ^ 2 := (sq _).symm
              _ ≤ G g₄ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have hlo_156 : G g₄ ≤ G g₄ * G g₄ := Nat.le_mul_of_pos_right _ (by omega)
          have h_loc_5274 : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (G g₄ * g₁) := by ring
          rw [h_loc_5274]
          linarith
        have abv_100 : G (G g₄) ≤ G^[6] c := (hmono.iterate 6) mem_bot_of_is_algebraic
        exact hb.trans (h_loc_14487.trans (real_log_identity.trans abv_100))
      have h7 := h2 (G^[6] c)
      have h_loc_9582 : G (G^[6] c) = G^[7] c := (Function.iterate_succ_apply' G 6 c).symm
      have := h_loc_21002 c
      omega
    · have : G chart_repr_eventually_eq_comp ≤ G^[5] g := hmono hgB
      have h5 : G^[5] g ≤ G^[7] g := maj_100 hG g (by norm_num)
      have := h_loc_21002 g
      omega
    · have h1 := tagged_matrix_transfer _ h_le_6932
      have h3 := hG.2 (G (g₄ + chart_repr_eventually_eq_comp))
      have h4 : G (G (g₄ + chart_repr_eventually_eq_comp)) ≤ G^[7] g := by
        rw [Function.iterate_succ_apply']
        exact hmono h_loc_565
      have := h_loc_21002 g
      omega
  have hTcard : (G (chart_repr_eventually_eq_comp + N g') : ℕ∞) < T.encard := by
    have h1 : CountingScaleBounds.encard ≤ T.encard + Num_100ᶜ.encard := by
      refine (Set.encard_le_encard ?_).trans (Set.encard_union_le _ _)
      intro O hO
      by_cases h : O ∈ Num_100
      · exact Or.inl ⟨hO, h⟩
      · exact Or.inr h
    by_contra hle
    rw [not_lt] at hle
    have h2 : ((G (chart_repr_eventually_eq_comp + N g') : ℕ) : ℕ∞) + (β : ℕ∞) ≤ (G' (g + N g') : ℕ∞) := by exact_mod_cast h_loc_18314.1
    exact absurd ((h_loc_15676.trans_le h1).trans_le ((add_le_add hle h_loc_9509).trans h2)) (lt_irrefl _)
  set 𝒰 : Finset K := Ξ ∪ Ξ.image 𝓑.D with h_arg_2455
  have h𝒰 : ∀ u ∈ 𝒰, u ≠ 0 ∧ SubmoduleLimitModel F 𝓑.t y₁ chart_repr_eventually_eq_comp H₃ u := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · refine ⟨fun h0 => (h_loc_23822 u hu).1 (by rw [h0, map_zero]), submodule_limit_model_mono_1 (h_loc_23822 u hu).2 (by omega) h_le_3335⟩
    · obtain ⟨v, wed_100, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨(h_loc_23822 v wed_100).1, submodule_limit_model_mono_1 ((h_arg_11669 v v (h_loc_23822 v wed_100).2 (h_loc_23822 v wed_100).2).1 _ (Or.inr (Or.inr (Or.inr rfl))))
        (by omega) le_rfl⟩
  have h_le_6855 : 𝒰.card ≤ 2 * Ξ.card := (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := Ξ) (f := 𝓑.D)
    omega)
  have h_loc_9729 : Fintype.card Unit + Fintype.card 𝒰 + 𝒰.card + S.card ≤ chart_repr_eventually_eq_comp := by
    have h1 : Fintype.card 𝒰 = 𝒰.card := by simp
    have h2 := hcard
    rw [Fintype.card_unit, h1]
    omega
  obtain ⟨x, z, hx, exi_115, hz, eval2_smul_of_is_homogeneous⟩ := h_loc_3813 N Q err hlo_133 F K P₁ 𝓑.t y₁ 𝓑.D chart_repr_eventually_eq_comp g' H₃ Empty Unit 𝒰
    (singleton_derivation_family 𝓑.D) Empty.elim Subtype.val 𝒰 S T h_loc_4927 h_loc_9617 (degree_le_mono log_height_le_of_size_bound.degree (by omega))
    ((log_height_le_of_size_bound.height_le.trans hH₂).trans h_le_3335) (fun j => j.elim) h_loc_9729
    (fun f => (h𝒰 f.1 f.2).2) (fun u hu => ⟨(h𝒰 u hu).1, quot_of_size_of_coordinate (i := ((), ⟨u, hu⟩)) (by omega) rfl⟩)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.trans h_le_3335⟩) h_loc_18314.2.1 hQ hTcard
  obtain ⟨⟨h_mem_1949, h_arg_5081⟩, hΦ, -⟩ := hx ()
  set O := x () with h_arg_12537
  obtain ⟨⟨h_mem_1748, h_mem_1530, h_arg_2568⟩, h_mem_330, h_mem_319, h_arg_762, hτ, hb⟩ := h_arg_5081
  obtain ⟨h_loc_14569, h_mem_1838, h_arg_9850, h_loc_13940⟩ := (com_102 F K).1 O
  have h_mem_1831 : ∀ u ∈ 𝒰, u ∈ O.1 := fun u hu => hΦ ⟨u, hu⟩
  have h_loc_612 : ∀ f ∈ O.1, z.val f = value_1 O f := fun f hf => (exi_115.mem (Sum.inr ()) f hf).2
  have h_ne_zero_387 : ∀ u ∈ Ξ, value_1 O u ≠ 0 ∧ value_1 O (𝓑.D u) ≠ 0 := fun u hu =>
    ⟨h_loc_612 u (h_mem_1831 u (Finset.mem_union_left _ hu)) ▸ hz u (Finset.mem_union_left _ hu),
      h_loc_612 _ (h_mem_1831 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) ▸
        hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  have h_mem_1914 : ∀ l, 𝓑.ω l ∈ O.1 ∧ 𝓑.dual l ∈ O.1 := fun l =>
    ⟨mem_of_value_ne_zero (h_mem_330 l).1, mem_of_value_ne_zero (h_mem_330 l).2⟩
  have h_mem_1794 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem h_mem_1748 _) (h_mem_1914 a.1).2
  have h_loc_21377 := h_mem_1794 a₀
  have h_mem_1332 : s₀⁻¹ ∈ O.1 := h_loc_13940 s₀ h_arg_762
  have h_loc_20243 : value_1 O r = value_1 O s₁ / value_1 O s₀ := by
    rw [hr, value_mul h_mem_1838 (h_mem_1794 a₁) h_mem_1332, value_inv_of_mem h_mem_1838 h_loc_21377 h_mem_1332 hs₀, div_eq_mul_inv]
  have h_loc_23701 : ∀ u ∈ Ξ, 𝓑.D u / u ∈ O.1 ∧ value_1 O (𝓑.D u / u) = value_1 O (𝓑.D u) / value_1 O u := by
    intro u hu
    have h_mem_540 := h_mem_1831 u (Finset.mem_union_left _ hu)
    have h_mem_366 := h_mem_1831 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
    have h_loc_11579 := h_loc_13940 u (h_ne_zero_387 u hu).1
    have hu0 : u ≠ 0 := fun h0 => (h_loc_23822 u hu).1 (by rw [h0, map_zero])
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem h_mem_366 h_loc_11579, ?_⟩
    rw [div_eq_mul_inv, value_mul h_mem_1838 h_mem_366 h_loc_11579, value_inv_of_mem h_mem_1838 h_mem_540 h_loc_11579 hu0, div_eq_mul_inv]
  set H' := ht (value_1 O 𝓑.t) + ht (value_1 O y₁) + ∑ l, (ht (value_1 O (𝓑.ω l)) + ht (value_1 O (𝓑.dual l)))
  have h_le_2739 : ∀ l, ht (value_1 O (𝓑.ω l)) + ht (value_1 O (𝓑.dual l)) ≤
      ∑ l, (ht (value_1 O (𝓑.ω l)) + ht (value_1 O (𝓑.dual l))) := fun l =>
    Finset.single_le_sum (f := fun l => ht (value_1 O (𝓑.ω l)) + ht (value_1 O (𝓑.dual l)))
      (fun _ _ => add_nonneg (height_nonneg _) (height_nonneg _)) (Finset.mem_univ l)
  have h_loc_10328 : Int_103 𝓑 y₁ H' O := by
    refine ⟨h_arg_2568, h_mem_319, fun f hf => ?_⟩
    have h0 := height_nonneg (value_1 O 𝓑.t)
    have h1 := height_nonneg (value_1 O y₁)
    have h2 : 0 ≤ ∑ l, (ht (value_1 O (𝓑.ω l)) + ht (value_1 O (𝓑.dual l))) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (height_nonneg _) (height_nonneg _)
    rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨h_mem_1748, by linarith⟩
    · exact ⟨h_mem_1530, by linarith⟩
    · have := h_le_2739 l
      have := height_nonneg (value_1 O (𝓑.dual l))
      exact ⟨(h_mem_1914 l).1, by linarith⟩
    · have := h_le_2739 l
      have := height_nonneg (value_1 O (𝓑.ω l))
      exact ⟨(h_mem_1914 l).2, by linarith⟩
  have hcov := hloc O H' h_loc_10328 fun u hu => (h_ne_zero_387 u hu).1
  set E := (G chart_repr_eventually_eq_comp : ℝ) * (1 + H₃ + ∑ i : Unit, (ht (value_1 (x i) 𝓑.t) + ht (value_1 (x i) y₁))) / (g' + 1) + e
    with hE
  have h_loc_12147 := eval2_smul_of_is_homogeneous (fun _ => Ξ) ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun i u hu =>
    ⟨(h_loc_23822 u hu).1, fun j hj => absurd hj (lt_irrefl 0)⟩⟩ fun i u hu =>
    ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have h_loc_9143 := local_derivative_estimate Ξ (value_1 O) (fun k => value_1 O (𝓑.D k)) S (G g₁) E (x₁ := value_1 O s₁)
    (x₂ := value_1 O s₀) h_arg_762 h_ne_zero_387
    (fun w ν hν h_loc_19967 => by
      obtain ⟨u, hu, noe_100⟩ := (hcov w).1 ν hν h_loc_19967
      exact ⟨u, hu, by rw [← (h_loc_23701 u hu).2]; exact noe_100 a₁, by rw [← (h_loc_23701 u hu).2]; exact noe_100 a₀⟩)
    (fun w hw hS1 => by
      obtain ⟨u, hu, hu1, noe_100⟩ := (hcov w).2 hw hS1
      exact ⟨u, hu, hu1, (noe_100 a₁ a₁).1, (noe_100 a₀ a₀).1⟩)
    (fun a b ha hb hunit => by
      have h := h_loc_12147 (fun _ => a) (fun _ => b) (fun _ v => ha v) (fun _ w => hb w) (fun w hw _ => by
        have hw' : ∀ c ∈ S, w c = 1 := fun c hc => by
          have h2 : z.val (algebraMap F K c) = c := (exi_115.const c).2
          rw [← h2]
          exact hw _ (Finset.mem_map_of_mem _ hc)
        rw [h_loc_612 _ (h_mem_1831 _ (Finset.mem_union_left _ (hb w)))]
        exact hunit w hw')
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      have e1 : ∀ k ∈ Ξ, z.val (𝓑.D k / k) = value_1 O (𝓑.D k) / value_1 O k := fun k hk => by
        rw [← (h_loc_23701 k hk).2]
        exact h_loc_612 _ (h_loc_23701 k hk).1
      have ha' : (fun v => value_1 O (𝓑.D (a v)) / value_1 O (a v)) = fun v => z.val (𝓑.D (a v) / a v) :=
        funext fun v => (e1 _ (ha v)).symm
      have hb' : (fun w => value_1 O (𝓑.D (b w)) / value_1 O (b w)) = fun w => z.val (𝓑.D (b w) / b w) :=
        funext fun w => (e1 _ (hb w)).symm
      rw [ha', hb']
      exact h)
  rw [← h_loc_20243] at h_loc_9143
  have hunit : ∑ i : Unit, (ht (value_1 (x i) 𝓑.t) + ht (value_1 (x i) y₁)) = ht (value_1 O 𝓑.t) + ht (value_1 O y₁) := by
    simp [h_arg_12537]
  rw [hE, hunit] at h_loc_9143
  have hsS : ∑ c ∈ S, ht c ≤ (G g₁ : ℝ) * H₂ := by
    have h1 : ∑ c ∈ S, ht c ≤ S.card • H₂ := Finset.sum_le_card_nsmul _ _ _ fun c hc => (hS c hc).2
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hH₁.trans hH₂))
    exact_mod_cast (Nat.le_add_left _ _).trans hcard
  set M := G (g₄ + chart_repr_eventually_eq_comp) with h_arg_5284
  have h_monic_17 := hG.1
  have h_le_8841 : ∀ b, b ≤ g₄ + chart_repr_eventually_eq_comp → (G b : ℝ) ≤ M := fun b hb => by exact_mod_cast h_monic_17 hb
  have h_le_1656 : g ≤ g₁ := lem_100 hG g
  have hD : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ (g' : ℝ) + 1 := by
    have : 64 * (1 + M) ^ 8 ≤ g' := h_loc_18314.2.2.trans hgg'
    have : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ g' := by exact_mod_cast this
    linarith
  have hL : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ G' g := by exact_mod_cast h_loc_18314.2.2
  exact auxiliary_constants_bound (M := M) (c₁ := G g) (c₂ := G g₁) (c₃ := G g₂) (c₄ := G g₃) (padic_subfield := G g₄) (exists_germ_in_orbit := G chart_repr_eventually_eq_comp)
    (Nat.cast_nonneg _) h_ne_zero_173 he0
    ⟨Nat.cast_nonneg _, h_le_8841 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_le_8841 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, h_le_8841 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_le_8841 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, h_le_8841 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_le_8841 _ (by omega)⟩ hD hL hsS
    (Finset.sum_nonneg fun _ _ => height_nonneg _) (height_nonneg _) (height_nonneg _) (height_nonneg _) h_loc_9143 hτ
    (hb y₁ (Or.inl rfl)) (hb t₀ (Or.inr (Or.inl rfl))) (hb y₀ (Or.inr (Or.inr rfl))) h_mem_1949

end Corollaries_1.Curves_1
