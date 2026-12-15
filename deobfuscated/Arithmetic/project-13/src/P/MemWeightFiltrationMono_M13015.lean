import P.PrimeFieldPolynomialLaw_M09190

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace indexed_coordinate_family_condition

theorem mem_weight_filtration_mono_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end indexed_coordinate_family_condition

theorem polynomial_criterion_of_prime_field (h₁ : mv_polynomial_system_condition) (h₂ : polynomial_dependence_condition) (h₃ : mv_polynomial_system_condition_2)
    (h₄ : polynomial_ideal_product_bound)
    (h₅ : ev_rename_polynomial_variables) (h₆ : polynomial_system_degree_condition) (h₇ : polynomial_system_coefficient_condition) : polynomial_system_specialization_condition := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := rename_polynomial_variables (PrimeLocalAnalysis.padic_matrix_set_transform p) n (Sum.inl : ι → level_index_type ι s) with hψ
  have h_le_515 : k ≤ k' := by omega
  have hd : (weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k).map ψ.toLinearMap ≤
      weight_filtration_1 p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k := by
    have := (h₂ p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (level_index_type ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (weight_filtration_1 p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k).map ψ.toLinearMap ≤
      weight_filtration_1 p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k' :=
    hd.trans (indexed_coordinate_family_condition.mem_weight_filtration_mono_2 p _ _ _ (by exact_mod_cast h_le_515))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (exists_universal_support_polynomial p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
      (extend_polynomial_family ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i)) := fun i =>
    h₇ p ι (level_index_type ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (level_index_type ι s) κ (level_index_1 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
        (extend_polynomial_family ρ u m i))
    h_le_515 hr
  have is_unit_of_matrix_base_change := h₁ p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (level_index_type ι s) κ (level_index_1 κ s) Unit n k k' s ψ _ _ τ
      (level_weight_1 τ) γ
    (fun j => γ j / 2) (fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (u j)) ^ g j)
    (fun j _ => disjoint_average_norm_dist_bounds p _ _ (X (sequence_windows u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ weighted_poly_filtration p n k' (extend_polynomial_family ρ u m) (sequence_windows u s) g (level_weight_1 τ)
        (fun j => γ j / 2) s :=
      is_unit_of_matrix_base_change (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (PrimeLocalAnalysis.padic_matrix_set_transform p) ι (level_index_type ι s) n Sum.inl τ (level_weight_1 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [level_weight_1]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (disjoint_average_norm_dist_bounds p _ _ (X (u j)) ^ g j) = disjoint_average_norm_dist_bounds p (fun _ : level_index_type ι s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : sequence_windows u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [sequence_windows, hj]
    rw [hb]
    refine h₄ p (level_index_type ι s) (level_index_1 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [extend_polynomial_family]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

private lemma le_half_of_quarter_bounds {x t J L : ℝ} (blo_104 : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem arithmetic_polynomial_condition_for_tuples : augmented_coordinate_level_weight_bounds := by
  intro F _ _ ι s J z u τ U V blo_104 hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change lie_hom_of_commutator (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change lie_hom_of_commutator (U j) ≤ 1 / 4 * (2 * J)
      exact le_half_of_quarter_bounds blo_104 hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change lie_hom_of_commutator (V j) ≤ 1 / 4 * (2 * J)
      exact le_half_of_quarter_bounds blo_104 hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 MvPolynomial NumberField translated_modular_norm

namespace has_negligible_height

variable {F : Type} [Field F] [NumberField F]

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x :=
  Real.log_nonneg (le_max_left _ _)

theorem lie_hom_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  simp [lie_hom_of_commutator, house]

theorem log_unit_neg_one : lie_hom_of_commutator (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [lie_hom_of_commutator, h]

theorem coeff_rename_eq_or_zero {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem complexity_rename_left {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (blo_104 : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : integral_polynomial_height_condition k Q J P) :
    integral_polynomial_height_condition (polynomial_complexity_step k) Q' (2 * J) (rename (Sum.inl : ι → level_index_type ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold polynomial_complexity_step
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * lie_hom_of_commutator x ≤ J → (Q' : ℝ) * lie_hom_of_commutator x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * lie_hom_of_commutator x ≤ Q * lie_hom_of_commutator x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (integer_invariant_nonneg x)
      linarith
    rcases coeff_rename_eq_or_zero Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, lie_hom_map_zero]; linarith

theorem binomial_relation_coeff_cases {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have h_loc_12064 : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, h_loc_12064, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end has_negligible_height

open has_negligible_height in
theorem polynomial_product_condition_holds : polynomial_product_condition_2 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ blo_104 hρ hm i
  rcases i with i | j
  · refine ⟨complexity_rename_left hk hQ blo_104 (ρ i) (hρ i).1, ?_⟩
    simp only [extend_polynomial_family, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [extend_polynomial_family, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold polynomial_complexity_step; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold polynomial_complexity_step; nlinarith
    · simp only [extend_polynomial_family, Sum.elim_inr]
      rcases binomial_relation_coeff_cases (m j) (x := (Sum.inl (u j) : level_index_type ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, log_unit_neg_one]; linarith
      · rw [h, lie_hom_map_zero]; linarith
    · simp [extend_polynomial_family, augmented_coordinates_1, (hm j).1]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open NumberField

private theorem integer_height_mul_le (a b : ℤ) : w_arith.derivation_finset_prod (a * b) ≤ w_arith.derivation_finset_prod a + w_arith.derivation_finset_prod b := by
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem log_residue_norm_mul_le {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    log_residue_norm (x * y) ≤ log_residue_norm x + log_residue_norm y := by
  unfold log_residue_norm
  rw [map_mul, ← add_div]
  gcongr
  exact integer_height_mul_le _ _

private theorem log_residue_norm_prod_le_1 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : log_residue_norm (∏ i ∈ t, f i) ≤ ∑ i ∈ t, log_residue_norm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [log_residue_norm, w_arith.derivation_finset_prod]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_residue_norm_mul_le _ _).trans (add_le_add le_rfl ih)

private theorem polynomial_complexity_step_cast (k : ℕ) : (polynomial_complexity_step k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [polynomial_complexity_step]

theorem logarithmic_number_field_bound_2 : polynomial_invariance_condition := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk blo_104 hL h_mem_1151 hM h_loc_9014 hm
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_380 : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, h_le_1456⟩ := h_mem_1151 j hj
    obtain ⟨-, h_loc_19390, exh_100, -⟩ := hm ⟨j, hj⟩
    have exists_ad_nilpotent_eigenvector_of_row_pairings : augmented_coordinates_1 z U V (sequence_windows u s j) = U ⟨j, hj⟩ := by simp [sequence_windows, hj, augmented_coordinates_1]
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    refine ⟨?_, h_loc_19390, div_nonneg hγ zero_le_two, ?_⟩
    · unfold polynomial_complexity_step
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (log_residue_norm (U ⟨j, hj⟩) / J) := by
        refine h_le_1456.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (log_residue_norm (U ⟨j, hj⟩) / (2 * J)) = g j * (log_residue_norm (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [polynomial_complexity_step_cast, h3]
      linarith
  · have hsum : ∑ j, log_residue_norm (m j) ≤ J := by
      calc ∑ j, log_residue_norm (m j) ≤ ∑ _j : Fin s, Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2) := by simp
        _ ≤ J := by
          by_cases h_lt_325 : 0 ≤ Real.log (9 * twice_degree_sq_mul_exp_log_discriminant F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) h_lt_325).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc log_residue_norm (M * ∏ j, m j) ≤ log_residue_norm M + ∑ j, log_residue_norm (m j) :=
          (log_residue_norm_mul_le _ _).trans (add_le_add le_rfl (log_residue_norm_prod_le_1 _ _))
      _ ≤ k * J + J := add_le_add h_loc_9014 hsum
      _ ≤ (polynomial_complexity_step k : ℝ) * (2 * J) := by
        rw [polynomial_complexity_step_cast]
        nlinarith [mul_nonneg (sub_nonneg.2 val_151) blo_104.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 val_151) (sub_nonneg.2 val_151)) blo_104.le]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition

end

end
