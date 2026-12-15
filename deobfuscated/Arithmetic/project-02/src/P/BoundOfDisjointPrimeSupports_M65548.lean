import P.WronskianProductBounds_M99564
import P.UniformPlaceBound_M12711

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

def finite_place_frame_bound : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s N g ν : ℕ) (b : Fin s → base_field)
  (l : FinitePlace F) (W : Finset ℕ) (G : ∀ w, Fin (dim g w) → K), MarkedNodePair C X b N → prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g →
  (∀ w ∈ W, 2 ≤ w) → l N.factorial = 1 → spanning_family_with_cartier_bounds C X g l ν G → ∀ v β, UniformSectionFrameBounds v l → ⇑v = hom_100 β → Num_100 β X b W G ν

def arithmetic_height_hypothesis : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s g ν : ℕ) (b : Fin s → base_field)
  (l : FinitePlace F) (W : Finset ℕ) (e G : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue base_field ℝ) (t κ : ℝ),
  PolynomialIdentityWitness X b → prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → (∀ w ∈ W, ∀ j, C.cartier_image_condition F (e w j)) →
  (∀ w ∈ W, ∀ j, C.cartier_image_condition F (G w j)) → (∀ v β, UniformSectionFrameBounds v l → ⇑v = hom_100 β → Num_100 β X b W G ν) → IsNonarchimedean v₀ → 0 < t →
  (∀ a : F, v₀ (up a) = l a ^ t) → (∀ w ∈ W, SquareCornerBounds v₀ X b w (e w) (t * κ)) →
  ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧
    ∀ (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (ρ : F), l ρ < 1 →
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) * Real.exp κ ≤ l ρ) → (∀ w ∈ W, (c w).det ≠ 0) ∧
        (∀ v β, UniformSectionFrameBounds v l → ⇑v = hom_100 β → Num_100 β X b W (aeval_preserves_congruence e c) ν) ∧ ∀ v, UniformSectionFrameBounds v l → ∀ w ∈ W,
          ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) base_field,
            (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, aeval_preserves_congruence e c w i = G w i + ∑ j, A i j • G w j

section

variable {K : Type} [Field K] [Algebra base_field K] {v : AbsoluteValue base_field ℝ} (wed_100 : IsNonarchimedean v) {N : ℕ}
  {e e' : Fin N → K} {t t' : ℕ → ℝ} {X : Frame base_field K} {s : ℕ} {b : Fin s → base_field}

include wed_100

theorem bound_of_disjoint_prime_supports {ι : Type} (s : Finset ι) (a : ι → base_field) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (a i) ≤ t) :
    v (∑ i ∈ s, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (wed_100 a b).trans (max_le ha hb)) (by simpa) h

theorem point_add_x_coordinate {r : ℕ} (c : Fin r → base_field) {ψ : K} {φ : Fin r → K} (h₀ : ValuedFieldExtensions_5.uniform_derivation_property v e N t ψ)
    (h : ∀ i, ValuedFieldExtensions_5.uniform_derivation_property v e N t' (φ i)) (hc : ∀ i j, v (c i) * t' j ≤ t j) : ValuedFieldExtensions_5.uniform_derivation_property v e N t (ψ + ∑ i, c i • φ i) := by
  choose a h1 h2 using h
  obtain ⟨a₀, rfl, h3⟩ := h₀
  refine ⟨fun j => a₀ j + ∑ i, c i * a i j, ?_, fun j hj => (wed_100 _ _).trans (max_le (h3 j hj)
    (bound_of_disjoint_prime_supports wed_100 _ _ ((v.nonneg _).trans (h3 j hj)) fun i _ => ?_))⟩
  · simp only [h1, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (h2 i j hj) (v.nonneg _)).trans (hc i j)

theorem valuation_perturbation_bound {w ν : ℕ} (li : LinearIndependent base_field e) (n1 : SquareCornerBounds v X b w e 0) (power_growth_estimate_of_le_pow : SquareCornerBounds v X b w e' 0)
    {A : Matrix (Fin N) (Fin N) base_field} (he : ∀ i, e' i = e i + ∑ j, A i j • e j) (ht : ∀ j, t j ≤ 1)
    (hA : ∀ i j, v (A i j) ≤ t j) (h_loc_16547 : ∀ j < ν, t j ≤ t' j) {φ : K} (h : ValuedFieldExtensions_5.uniform_derivation_property v e N t φ) : ValuedFieldExtensions_5.uniform_derivation_property v e' ν t' φ := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', h'⟩ := (Submodule.mem_span_range_iff_exists_fun base_field).1
    (show ∑ j, c j • e j ∈ Submodule.span base_field (.range e') by
      rw [power_growth_estimate_of_le_pow.1, ← n1.1]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have int : ∀ i, v (c' i) ≤ 1 := fun i => by
    have a1 := (power_growth_estimate_of_le_pow.2 c').1
    have a2 := (n1.2 c).2
    rw [Real.exp_zero, one_mul] at a1 a2
    rw [h'] at a1
    exact (le_ciSup (Finite.bddAbove_range fun i => v (c' i)) i).trans (a1.trans (a2.trans
      (Real.iSup_le (fun j => (hc j j.2).trans (ht j)) zero_le_one)))
  have eq : ∀ j, c' j + ∑ i, c' i * A i j = c j := Fintype.linearIndependent_iffₛ.1 li _ _ (by
    rw [← h']
    simp only [he, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm])
  refine ⟨c', h'.symm, fun j hj => le_trans ?_ (h_loc_16547 j hj)⟩
  rw [eq_sub_of_add_eq (eq j), sub_eq_add_neg]
  refine (wed_100 _ _).trans (max_le (hc j j.2) ?_)
  rw [v.map_neg]
  refine bound_of_disjoint_prime_supports wed_100 _ _ ((v.nonneg _).trans (hc j j.2)) fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (int i)).trans (hA i j)

theorem square_corner_independence_bound {g n₀ n₁ ν T : ℕ} {G G' : ∀ w, Fin (dim g w) → K} {q : base_field} {m : ℕ → ℕ} (hq : v q ≤ 1)
    (hm : ∀ j, m j ≤ T + 1) (li : LinearIndependent base_field (G (2 * n₀ + n₁ + 1)))
    (n1 : SquareCornerBounds v X b (2 * n₀ + n₁ + 1) (G (2 * n₀ + n₁ + 1)) 0)
    (power_growth_estimate_of_le_pow : SquareCornerBounds v X b (2 * n₀ + n₁ + 1) (G' (2 * n₀ + n₁ + 1)) 0)
    (hA : ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) base_field,
      (∀ i j, v (A i j) ≤ v q ^ (T + 1)) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j)
    (h : Wro_100 v X n₀ n₁ G q ν m) : WronskianValuationBounds v X n₀ n₁ G' q ν m 0 := by
  have q0 := v.nonneg q
  have bracket_quadratic_form_le : ∀ k, v q ^ k ≤ 1 := fun k => pow_le_one₀ q0 hq
  have definable_formula_exists_arrays : v q ^ (T + 1) ≤ v q := by simpa using pow_le_pow_of_le_one q0 hq (Nat.le_add_left 1 T)
  have lin : ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ (t t' : ℕ → ℝ) (f : K →ₗ[base_field] K) i, (∀ j, 0 ≤ t' j ∧ v q ^ (T + 1) * t' j ≤ t j) →
      ValuedFieldExtensions_5.uniform_derivation_property v (G (2 * n₀ + n₁ + 1)) _ t (f (G w i)) → (∀ j, ValuedFieldExtensions_5.uniform_derivation_property v (G (2 * n₀ + n₁ + 1)) _ t' (f (G w j))) →
        ValuedFieldExtensions_5.uniform_derivation_property v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) t (f (G' w i)) := fun w hw t t' f i ht h1 h2 => by
    obtain ⟨A, a1, a2⟩ := hA w hw
    simp only [a2, map_add, map_sum, map_smul]
    exact point_add_x_coordinate wed_100 _ h1 h2 fun k j => (mul_le_mul_of_nonneg_right (a1 i k) (ht j).1).trans (ht j).2
  have analytic_of_eigenspace_span := fun w hw (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) f i h =>
    lin w hw t t f i (fun j => ⟨ht j, mul_le_of_le_one_left (ht j) (bracket_quadratic_form_le _)⟩) (h i) h
  obtain ⟨A, a1, a2⟩ := hA (2 * n₀ + n₁ + 1) (by simp [homogeneous_elimination_estimate])
  refine ⟨fun i i' l => ?_, fun i l hi => ?_⟩
  · have t0 : ∀ j, 0 ≤ if j < ν then v q ^ m j else 1 := fun j => by split_ifs <;> positivity
    refine valuation_perturbation_bound wed_100 li n1 power_growth_estimate_of_le_pow a2 (t := fun j => if j < ν then v q ^ m j else 1)
      (fun j => by split_ifs <;> simp [bracket_quadratic_form_le]) (fun i j => (a1 i j).trans ?_) (fun j hj => by simp [hj]) ?_
    · split_ifs
      exacts [pow_le_pow_of_le_one q0 hq (hm j), bracket_quadratic_form_le _]
    refine analytic_of_eigenspace_span n₁ (by simp [homogeneous_elimination_estimate]) _ t0 (.mulLeft base_field _) l fun l => ?_
    refine analytic_of_eigenspace_span n₀ (by simp [homogeneous_elimination_estimate]) _ t0 (.mulRight base_field (G n₁ l) ∘ₗ
      (.mulLeft base_field (G' n₀ i) ∘ₗ X.D - .mulRight base_field (X.D (G' n₀ i)))) i' fun i' => ?_
    exact analytic_of_eigenspace_span n₀ (by simp [homogeneous_elimination_estimate]) _ t0 (.mulRight base_field (G n₁ l) ∘ₗ
      (.mulRight base_field (X.D (G n₀ i')) - .mulLeft base_field (G n₀ i') ∘ₗ X.D)) i fun i => h.wr i i' l
  · have t1 : ∀ (p : Prop) [Decidable p], v q ≤ (if p then v q else 1) ∧ (if p then v q else 1) ≤ 1 := fun p _ => by
      split_ifs <;> simp [hq]
    refine valuation_perturbation_bound wed_100 li n1 power_growth_estimate_of_le_pow a2 (t := fun j => if ν ≤ i ∧ j < ν then v q else 1) (fun j => (t1 _).2)
      (fun i j => (a1 i j).trans (definable_formula_exists_arrays.trans (t1 _).1)) (fun j hj => by simp [hi, hj]) ?_
    refine analytic_of_eigenspace_span _ (by simp [homogeneous_elimination_estimate]) _ (fun j => q0.trans (t1 _).1) (.mulLeft base_field _) l fun l => ?_
    exact lin 2 (by simp [homogeneous_elimination_estimate]) _ (fun _ => 1) (.mulRight base_field (G _ l)) i
      (fun j => ⟨zero_le_one, (mul_one _).trans_le (definable_formula_exists_arrays.trans (t1 _).1)⟩) (h.sq i l)
      fun i => (h.sq i l).imp fun c h => ⟨h.1, fun j hj => (h.2 j hj).trans (t1 _).2⟩

end

theorem finite_place_frame_estimate (hPL : AbsoluteValueExtensionLaws) (local_measure_eq : DifferentialExactnessHypotheses) (h_loc_3728 : global_height_hypothesis_1) (h_loc_12389 : finite_frobenius_lift_radii) (hW : wronskian_product_span_inclusion) (hO : square_corner_bounds_of_compatible_maps) :
    finite_place_frame_bound := by
  intro F K _ _ _ _ _ _ n C X s N g ν b l W G hP hgen hg polynomial_compatibility_6 h_ne_zero_180 ⟨T, h1, h2⟩ v β hA wed_100
  obtain ⟨P⟩ := hPL.finite_place_sum_bound F
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels X ≤ N := by have := hP.le; omega
  have h_ne_zero_795 : ∀ x, v x = (β x : ℝ) := fun x => congrFun wed_100 x
  have h_le_8635 : v (N.factorial : base_field) = 1 := hA.nat_cast_eq_prime_pow_mul_unit h_ne_zero_180
  have h_le_5552 : β (N.factorial : base_field) = 1 := by
    have := h_le_8635; rw [h_ne_zero_795] at this; exact_mod_cast this
  have hvp : v (P.p l : base_field) < 1 := hA.lt_one_of_frame_bound (P.lt l)
  have h_loc_18879 : β (P.p l : base_field) < 1 := by
    have := hvp; rw [h_ne_zero_795] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.finite_place_le_one_of_mem a)
  have scaled_ball_mean_le_integral : ∀ c, ∀ ρ > 0, ∀ μ, PowerSeriesFrobeniusLift β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.cartier_image_condition F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap base_field K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := h_loc_3728 K X s b hP.branch v β N wed_100 exists_weighted_homogeneous_monic_relation c ρ hρ μ hD
    obtain ⟨θ, h_ne_zero_1249, h_mem_679, h_le_5313, h_mem_1135⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, h_ne_zero_1249, ?_, fun w hw j => h_le_5313 w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 h_mem_679
      rwa [h_le_8635, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := h_mem_1135 hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [h_le_8635, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have exists_norm_reduction := polynomial_compatibility_6 w hw
    rw [← wed_100]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) wed_100 exists_weighted_homogeneous_monic_relation h_le_8635 hp0 hvp (by omega)
      (((local_measure_eq K X).1 g w hgen hg exists_norm_reduction).2 _ (h1 w exists_norm_reduction).1) (h1 w exists_norm_reduction).1 (fun j c ρ hρ μ hD => ?_) (hCA w exists_norm_reduction)
    obtain ⟨θ, h_ne_zero_1249, h_le_5931, h_le_5313, -⟩ := scaled_ball_mean_le_integral c ρ hρ μ hD
    exact global_height_bound_of_place_comparisons.low h_ne_zero_1249 hρ h_le_5931 (h_le_5313 w exists_norm_reduction j)
  · obtain ⟨θ, h_ne_zero_1249, h_le_5931, h_le_5313, -⟩ := scaled_ball_mean_le_integral c ρ hρ μ hD
    exact global_height_bound_of_place_comparisons.low h_ne_zero_1249 hρ h_le_5931 (h_le_5313 w (polynomial_compatibility_6 w hw) j)
  · have hR := h_loc_12389 F K n C X s N b β (P.p l) T i hP hp0 h_loc_18879
    refine ⟨hR.toFinset, fun ρ hρ h_loc_1613 μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.cartier_image_condition F φ} ∉ T := fun h => h_loc_1613 (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, h_ne_zero_1249, h_le_5931, h_le_5313, h_mem_1135⟩ := scaled_ball_mean_le_integral (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := h_mem_1135 hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have exists_norm_reduction := polynomial_compatibility_6 w hw
    obtain ⟨a, ha⟩ := h3 w exists_norm_reduction j
    obtain ⟨a', ha'⟩ := h3 w exists_norm_reduction j'
    exact hW K X s b hP.branch β N w exists_weighted_homogeneous_monic_relation h_le_5552 (b i) ρ hρ μ hD θ (G w j) (G w j') a a' h_ne_zero_1249 h_le_5931
      (h_le_5313 w exists_norm_reduction j) (h_le_5313 w exists_norm_reduction j') ha ha'

theorem matrix_bound_of_differential_exactness (T : Val.EquivariantRadialContraction) (hR : galois_derivation_and_linear_descent) (hF : DifferentialExactnessHypotheses) (hM : prime_power_window_of_small_perturbation) : arithmetic_height_hypothesis := by
  intro F K _ _ _ _ _ _ n C X s g ν b l W e G v₀ t κ hP hg h2 hW h_loc_12647 he extend_with_witnesses G2 wed_100 ht h_ne_zero_17 hn
  have a₀ : UniformSectionFrameBounds v₀ l := ⟨wed_100, t, ht, h_ne_zero_17⟩
  obtain ⟨β₀, hβ₀⟩ := T.valuation_compatibility_16 base_field v₀ (nat_cast_le_one_of_nonarchimedean_1 wed_100)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → SquareCornerBounds v₀ X b w f δ →
      SquareCornerBounds v₀ X b w f' δ' → (∀ j, C.cartier_image_condition F (f j)) → (∀ j, C.cartier_image_condition F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 power_growth_estimate_of_le_pow r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun base_field).1
        (show f' i ∈ Submodule.span base_field (.range f) by rw [n1.1, ← power_growth_estimate_of_le_pow.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have evr_100 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have blm_100 := (power_growth_estimate_of_le_pow.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → base_field) j • f' j = f' i by simp [Pi.single_apply]] at blm_100
      rw [ha] at evr_100
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← h_ne_zero_17, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact evr_100.trans (mul_le_mul_of_nonneg_left (blm_100.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (i_sup_single_le_one v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have h_le_391 : ∀ w ∈ W, SquareCornerBounds v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).mab_100 w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (h_le_391 w hw) (he w hw) (extend_with_witnesses w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c ρ hρ hc => ?_⟩
  have mat : ∀ v, UniformSectionFrameBounds v l → ∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) base_field,
      (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, aeval_preserves_congruence e c w i = G w i + ∑ j, A i j • G w j := fun v wed_100 w hw => by
    obtain ⟨c', evr_100, blm_100⟩ := co w hw _ _ 0 _ (zero_add _) (h_le_391 w hw) (hn w hw) (extend_with_witnesses w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => bound_of_disjoint_prime_supports wed_100.1 _ _ (v.nonneg _) fun j _ => ?_,
      fun i => ?_⟩
    · rw [wed_100.valuation_le_iff_inv_mul_mem_comap, map_mul]
      exact (mul_le_mul_of_nonneg_left (evr_100 j k) (apply_nonneg _ _)).trans (hc w hw i j)
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← blm_100]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  have good : ∀ v β, UniformSectionFrameBounds v l → ⇑v = hom_100 β → Num_100 β X b W (aeval_preserves_congruence e c) ν := fun v β wed_100 hβ =>
    hM K X s b hP β W g ν G _ h_loc_12647 (G2 v β wed_100 hβ) fun w hw => (mat v wed_100 w hw).imp fun A h => ⟨fun i j => by
      have := (h.1 i j).trans_lt ((wed_100.valuation_comparison_of_uniformizer ρ).2 hρ)
      rw [hβ] at this
      exact_mod_cast this, h.2⟩
  refine ⟨fun w hw h => ?_, good, mat⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F base_field)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).mab_100 w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
