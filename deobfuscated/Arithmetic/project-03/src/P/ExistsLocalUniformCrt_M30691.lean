module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section

namespace w_arith.AbelianHeights_1.Dual

open NumberField Neron_1
open scoped NNReal ENNReal

namespace uniform_multiple_field_point_existence

private lemma mem_valuation_subring_of_integral_6 {E : Type} [Field E] (O : ValuationSubring E) {y : E}
    (hy : IsIntegral ℤ y) : y ∈ O := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hint : IsIntegral O y := by
    refine ⟨p.map (Int.castRingHom O), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpy
    exact RingHom.ext_int _ _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hz]
  exact z.2

private lemma number_field_denominator_condition {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
    (S : ι → Subring K) (hO : ∀ i (d : 𝓞 L), algebraMap L K (algebraMap (𝓞 L) L d) ∈ S i) (x : ι → K)
    (hx : ∀ i, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ∀ i, algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i := by
  classical
  choose e he hm using hx
  refine ⟨∏ i, e i, Finset.prod_ne_zero_iff.2 fun i _ => he i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
  have h : algebraMap L K (algebraMap (𝓞 L) L (e i * ∏ j ∈ Finset.univ.erase i, e j)) * x i =
      algebraMap L K (algebraMap (𝓞 L) L (∏ j ∈ Finset.univ.erase i, e j)) *
        (algebraMap L K (algebraMap (𝓞 L) L (e i)) * x i) := by
    simp only [map_mul]; ring
  rw [h]
  exact mul_mem (hO i _) (hm i)

section DifferentialExactness
variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

private lemma gram_form_neg (φ : F) (x : Fin g → F) : gram_form_eq_quadratic_of_sum L (-φ) x = -gram_form_eq_quadratic_of_sum L φ x := neg_smul _ _

private lemma homogenize_mul_1 (c φ : F) (x : Fin g → F) : gram_form_eq_quadratic_of_sum L (c * φ) x = c • gram_form_eq_quadratic_of_sum L φ x := mul_smul _ _ _

end DifferentialExactness

private lemma valued_subfield_map_compatibility_1 (h_le_5627 : gram_sum_zero_base_change) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g n : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) (φ : F) (x : Fin g → F) (c : Fin n → F)
    (f : Fin n → Fin g → F) (e : gram_form_eq_quadratic_of_sum L φ x = ∑ j, gram_form_eq_quadratic_of_sum L (c j) (f j)) :
    gram_form_eq_quadratic_of_sum L' (ψ φ) (ψ ∘ x) = ∑ j, gram_form_eq_quadratic_of_sum L' (ψ (c j)) (ψ ∘ f j) := by
  have := (h_le_5627 L F L' F' a ψ g (n + 1) (Fin.cons φ fun j => -c j : Fin (n + 1) → F)
    (Fin.cons x f : Fin (n + 1) → Fin g → F) h).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, gram_form_neg, Finset.sum_neg_distrib, e, add_neg_cancel])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, gram_form_neg, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.1 this

private lemma valued_subfield_map_compatibility (h_le_5627 : gram_sum_zero_base_change) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {φ φ' : F} {x x' : Fin g → F}
    (e : gram_form_eq_quadratic_of_sum L φ x = gram_form_eq_quadratic_of_sum L φ' x') : gram_form_eq_quadratic_of_sum L' (ψ φ) (ψ ∘ x) = gram_form_eq_quadratic_of_sum L' (ψ φ') (ψ ∘ x') := by
  have := valued_subfield_map_compatibility_1 h_le_5627 a ψ h φ x ![φ'] ![x'] (by simpa using e)
  simpa using this

private lemma valued_subfield_extension_compatibility (h_le_5627 : gram_sum_zero_base_change) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a)
    (halg : letI := a.toAlgebra; Algebra.IsAlgebraic L L') (hT : ∃ T : Fin g → F, Dua_100 L T) {φ φ' : F}
    {x x' : Fin g → F} (e : gram_form_eq_quadratic_of_sum L' (ψ φ) (ψ ∘ x) = gram_form_eq_quadratic_of_sum L' (ψ φ') (ψ ∘ x')) : gram_form_eq_quadratic_of_sum L φ x = gram_form_eq_quadratic_of_sum L φ' x' := by
  have := (h_le_5627 L F L' F' a ψ g 2 ![φ, -φ'] ![x, x'] h).2 halg hT (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, gram_form_neg, e,
      add_neg_cancel])
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, gram_form_neg] at this
  exact add_neg_eq_zero.1 this

private lemma number_field_embedding_condition_3 {L : Type} [Field L] [NumberField L] (a : L →+* base_field) :
    letI := a.toAlgebra; Algebra.IsAlgebraic L base_field := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L base_field := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

private lemma gram_form_ne_zero_of_algebraic_independent (h_le_6850 : intermediate_valuation_restriction) {F : Type} [Field F] [Algebra base_field F] {g : ℕ} {φ : F}
    {x : Fin g → F} (hx : Dua_100 base_field x) (hφ : φ ≠ 0) : gram_form_eq_quadratic_of_sum base_field φ x ≠ 0 := by
  have h1 : gram_form_eq_quadratic_of_sum base_field 1 x ≠ 0 := ((h_le_6850 base_field F g x).2.1).1 hx.1
  have e : gram_form_eq_quadratic_of_sum base_field φ x = φ • gram_form_eq_quadratic_of_sum base_field 1 x := by
    rw [← homogenize_mul_1, mul_one]
  rw [e]
  exact smul_ne_zero hφ h1

private lemma proper_flat_model_map_algebra_map {L K E : Type} [Field L] [Field K] [Algebra L K] [Field E] [Algebra base_field E]
    {a : L →+* base_field} {ψ : K →+* E} (h : ProperFlatModel a ψ) (k : L) :
    ψ (algebraMap L K k) = algebraMap base_field E (a k) :=
  RingHom.congr_fun h.1 k

private lemma archimedean_contribution_finite (special_linear : extends_number_field_embedding) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    (a : L →+* base_field) (m : AffineFunctionFieldModel L K g)
    (h : ∀ σ : base_field →+* ℂ, 0 < m.archimedean_contribution (σ.comp a) ∧ m.archimedean_contribution (σ.comp a) < ⊤) : m.Regular_1 := by
  intro s
  obtain ⟨σ, rfl⟩ := (special_linear L a).2.2.1 s
  exact h σ

private lemma exists_local_uniform_crt (h_loc_18930 : additive_lattice_condition) (hAB : integral_subgroup_condition) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra base_field E] {a : L →+* base_field} {ψ : K →+* E} (hψ : ProperFlatModel a ψ) {g : ℕ}
    {φ : E} {x : Fin g → E} (hx : Dua_100 base_field x) (hφ : φ ≠ 0) (hr : φ ∈ Set.range ψ)
    (hrx : ∀ j, x j ∈ Set.range ψ) :
    ∃ (φ' : K) (x' : Fin g → K) (m : AffineFunctionFieldModel L K g), ψ φ' = φ ∧ ψ ∘ x' = x ∧ Dua_100 L x' ∧
      m.gram_form_eq_quadratic_of_sum = gram_form_eq_quadratic_of_sum L φ' x' ∧ ∀ σ : base_field →+* ℂ, m.archimedean_contribution (σ.comp a) = archimedean_height σ φ x := by
  obtain ⟨φ', rfl⟩ := hr
  choose x' hx' using hrx
  obtain rfl : ψ ∘ x' = x := funext hx'
  have hB := hAB L K E a ψ hψ g φ' x'
  have hxL : Dua_100 L x' := hB.1.2 hx
  have hφ' : φ' ≠ 0 := fun h => hφ (by rw [h, map_zero])
  obtain ⟨m, hc, co_mul_vec_eq_map_of_real_mul_vec⟩ := ((h_loc_18930 L K g).2 φ' x' hxL hφ').1
  have h_loc_18213 : (fun j => (m.coord j : K)) = x' := funext co_mul_vec_eq_map_of_real_mul_vec
  refine ⟨φ', x', m, rfl, rfl, hxL, ?_, fun σ => ?_⟩
  · simp only [AffineFunctionFieldModel.gram_form_eq_quadratic_of_sum, gram_form_eq_quadratic_of_sum, hc, co_mul_vec_eq_map_of_real_mul_vec]
  · rw [hB.2 hxL hφ' σ, ← ((h_loc_18930 L K g).1 m).2 (σ.comp a), hc, h_loc_18213]

private lemma affine_function_field_of_proper_flat_model (h_loc_18930 : additive_lattice_condition) (hAB : integral_subgroup_condition) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra base_field E] {a : L →+* base_field} {ψ : K →+* E} (hψ : ProperFlatModel a ψ) {g : ℕ}
    (m : AffineFunctionFieldModel L K g) (hm : m.Regular_1) : plane_parametrization_condition (ψ (m.coeff : K)) (ψ ∘ fun j => (m.coord j : K)) := by
  have hb : Dua_100 L (fun j => (m.coord j : K)) := ((h_loc_18930 L K g).1 m).1
  have eva_108 : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hB := hAB L K E a ψ hψ g (m.coeff : K) (fun j => (m.coord j : K))
  refine ⟨hB.1.1 hb, (map_ne_zero ψ).2 eva_108, fun σ => ?_⟩
  rw [hB.2 hb eva_108 σ, ((h_loc_18930 L K g).1 m).2]
  exact hm _

private lemma exists_nonzero_integral_multiple_of_algebraic {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma integral_denominator_set_transfer {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma mem_of_integral_over_integers {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2


private lemma period_evaluation_of_valued_subfield (h_le_5627 : gram_sum_zero_base_change) (h_loc_12429 : exists_evaluation_coordinate_integral_ratios) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hS : Siegel_1 τ) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} (hcone : period_evaluation_compatible L i τ M F ρ) {E : Type} [Field E]
    [Algebra base_field E] {a : L →+* base_field} {ψ : evaluation_field hM ρ →+* E} (nonvanishing_on_closed_ball_of_frequently : ProperFlatModel a ψ)
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g)
    (hlo_136 : ∀ b, ∃ (n : ℕ) (A : Fin n → evaluation_field hM ρ) (I : Fin n → Fin g → Der_100 g M),
      (∀ j, A j ∈ affine_chart_to_sections hM ρ b) ∧
        m.base_change_volume_form L (evaluation_field hM ρ) = ∑ j, A j • top_differential_form_1 hM ρ b (I j)) :
    lattice_matrix_condition (ψ (m.coeff : evaluation_field hM ρ)) (ψ ∘ fun j => (m.coord j : evaluation_field hM ρ)) := by
  classical
  choose n A I hA complex_function_pairing using hlo_136
  have hO : ∀ b (d : 𝓞 L), algebraMap L (evaluation_field hM ρ) (algebraMap (𝓞 L) L d) ∈
      evaluation_subring hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hmul : ∀ p : Σ b, Fin (n b), ∃ d : 𝓞 L, d ≠ 0 ∧
      algebraMap L _ (algebraMap (𝓞 L) L d) * A p.1 p.2 ∈ evaluation_subring hM ρ p.1 := by
    rintro ⟨b, j⟩
    refine integral_denominator_set_transfer _ (hO b) ?_ (hA b j)
    rintro k (hk | ⟨c, rfl⟩)
    · obtain ⟨d, hd, hint⟩ := exists_nonzero_integral_multiple_of_algebraic hk
      exact ⟨d, hd, Subring.subset_closure (Or.inl hint)⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one, map_one, one_mul]
      exact Subring.subset_closure (Or.inr ⟨c, rfl⟩)
  obtain ⟨D, hD, h_loc_21879⟩ := number_field_denominator_condition (fun p : Σ b, Fin (n b) => evaluation_subring hM ρ p.1)
    (fun p => hO p.1) (fun p => A p.1 p.2) hmul
  have hD' : algebraMap (𝓞 L) L D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD)
  refine ⟨a (algebraMap (𝓞 L) L D), Finset.univ.image fun b =>
    (Finset.univ.image fun c => ψ (evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b)) ∪
      Finset.univ.image fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
    (map_ne_zero a).2 hD', fun O => ?_, fun S hS => ?_⟩
  · have hV : ∀ d : 𝓞 L, algebraMap L _ (algebraMap (𝓞 L) L d) ∈ O.comap ψ := fun d =>
      ValuationSubring.mem_comap.2 (mem_valuation_subring_of_integral_6 O
        ((NumberField.RingOfIntegers.isIntegral_coe d).map (ψ.comp (algebraMap L _)).toIntAlgHom))
    obtain ⟨b, hb⟩ := h_loc_12429 g M hM τ hS L i F ρ hcone (O.comap ψ)
    have hle : evaluation_subring hM ρ b ≤ (O.comap ψ).toSubring :=
      Subring.closure_le.2 (Set.union_subset (fun k hk => mem_of_integral_over_integers _ hV hk)
        (by rintro _ ⟨c, rfl⟩; exact hb c))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hb c)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hle (h_loc_21879 ⟨b, j⟩))
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hS
    refine ⟨n b, fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
      fun j k => ψ (evaluation_coordinate hM ρ (I b j k) / evaluation_coordinate hM ρ b), fun j =>
        ⟨Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
          fun k => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩, ?_⟩
    have e₀ : gram_form_eq_quadratic_of_sum L (algebraMap L (evaluation_field hM ρ) (algebraMap (𝓞 L) L D) *
        (m.coeff : evaluation_field hM ρ)) (fun j => (m.coord j : evaluation_field hM ρ)) =
        ∑ j, gram_form_eq_quadratic_of_sum L (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j)
          fun k => evaluation_coordinate hM ρ (I b j k) / evaluation_coordinate hM ρ b := by
      have e : gram_form_eq_quadratic_of_sum L (m.coeff : evaluation_field hM ρ) (fun j => (m.coord j : evaluation_field hM ρ)) =
          m.base_change_volume_form L (evaluation_field hM ρ) := by
        rfl
      rw [homogenize_mul_1, e, complex_function_pairing b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [homogenize_mul_1]; rfl
    have e₁ := valued_subfield_map_compatibility_1 h_le_5627 a ψ nonvanishing_on_closed_ball_of_frequently.1 _ _ _ _ e₀
    rw [map_mul, proper_flat_model_map_algebra_map nonvanishing_on_closed_ball_of_frequently] at e₁
    exact e₁

end uniform_multiple_field_point_existence

open uniform_multiple_field_point_existence in
public theorem core_arithmetic_condition : arithmetic_reduction_hypothesis := by
  intro h_le_6850 h_le_5627 h_loc_18930 hAB special_linear h_mem_1944 h_loc_6413 h_loc_8440 hSA hCS h_loc_12429
  unfold number_field_differential_condition_17 at h_loc_6413
  unfold integral_model_hypothesis at h_loc_8440
  unfold dedekind_extension_condition_68 at hSA
  unfold volume_form_eq_sum_top_forms at hCS
  choose M₁ hM₁ h_loc_6413 using h_loc_6413
  choose M₂ hM₂ h_loc_8440 using h_loc_8440
  choose M₃ h_loc_4806 hSA using hSA
  choose M₄ h_loc_2953 hCS using hCS
  refine ⟨fun g => M₁ g * M₂ g * M₃ g * M₄ g,
    fun g => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hM₁ g) (hM₂ g)) (h_loc_4806 g)) (h_loc_2953 g), ?_⟩
  intro _ g M hM τ hE hτ E _ _ t ht hg hdvd
  have hS : Siegel_1 τ := hτ.1
  have d₁ : M₁ g ∣ M := dvd_trans ⟨M₂ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₂ : M₂ g ∣ M := dvd_trans ⟨M₁ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₃ : M₃ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₄ g, by ring⟩ hdvd
  have h_le_4040 : M₄ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₃ g, by ring⟩ hdvd
  obtain ⟨L₀, _, _, a₀, y₀, F₀, _, _, ρ₀, h_loc_16503, hy₀, h_loc_21639, h_arg_13830, h_arg_8656, h_arg_7382, -, -⟩ :=
    h_mem_1944 g M hM τ hE hτ E t ht hg ∅
  obtain ⟨m₀, hm₀⟩ := h_loc_6413 g M hM d₁ τ hS L₀ _ y₀ hy₀ h_loc_21639 h_arg_13830 F₀ ρ₀ h_arg_8656
  obtain ⟨φ₀, x₀, h_arg_1361, h_arg_2259⟩ : ∃ (φ₀ : E) (x₀ : Fin g → E), plane_parametrization_condition φ₀ x₀ ∧ lattice_matrix_condition φ₀ x₀ :=
    ⟨_, _, affine_function_field_of_proper_flat_model h_loc_18930 hAB h_arg_7382 m₀ hm₀,
      period_evaluation_of_valued_subfield h_le_5627 h_loc_12429 hM hS h_arg_8656 h_arg_7382 m₀ (hCS g M hM h_le_4040 τ hS L₀ _ y₀ hy₀ F₀ ρ₀ h_arg_8656 m₀ hm₀)⟩
  refine ⟨φ₀, x₀, h_arg_1361, h_arg_2259, fun φ x => ⟨fun hreg => ?_, fun c hx hφ he σ => ?_⟩⟩
  · classical
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, h_loc_22722, h_arg_2079, h_loc_1142, hS₁, -⟩ :=
      h_mem_1944 g M hM τ hE hτ E t ht hg (insert φ (insert φ₀ (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', -, hm, parabolic_automorphism_of_scale⟩ :=
      exists_local_uniform_crt h_loc_18930 hAB h_loc_1142 hreg.1 hreg.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨h_arg_14334, x₀', m', h_arg_5724, h_loc_5980, -, hm', h_le_2030⟩ :=
      exists_local_uniform_crt h_loc_18930 hAB h_loc_1142 h_arg_1361.1 h_arg_1361.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r : m.Regular_1 := archimedean_contribution_finite special_linear a₁ m fun σ => by rw [parabolic_automorphism_of_scale]; exact hreg.2.2 σ
    have r' : m'.Regular_1 := archimedean_contribution_finite special_linear a₁ m' fun σ => by rw [h_le_2030]; exact h_arg_1361.2.2 σ
    obtain ⟨k, -, hk⟩ := h_loc_8440 g M hM d₂ τ hS L₁ _ y₁ hy₁ hζ₁ h_loc_22722 F₁ ρ₁ h_arg_2079 m m' r r'
    refine ⟨a₁ k, ?_⟩
    rw [hm, hm', ← homogenize_mul_1] at hk
    have := valued_subfield_map_compatibility h_le_5627 a₁ ψ₁ h_loc_1142.1 hk
    rwa [hφ', hx', map_mul, h_loc_5980, proper_flat_model_map_algebra_map h_loc_1142, h_arg_5724] at this
  · classical
    have hc : c ≠ 0 := by
      rintro rfl
      apply gram_form_ne_zero_of_algebraic_independent h_le_6850 hx hφ
      rw [he, map_zero, zero_mul]
      exact zero_smul _ _
    have eval_weighted_homogeneous_smul_1 : ∀ σ : base_field →+* ℂ, archimedean_height σ (algebraMap base_field E c * φ₀) x₀ =
        (‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedean_height σ φ₀ x₀ :=
      fun σ => ((h_loc_18930 base_field E g).2 _ _ h_arg_1361.1 h_arg_1361.2.1).2 σ c hc
    have hc0 : algebraMap base_field E c * φ₀ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) h_arg_1361.2.1
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, h_loc_22722, h_arg_2079, h_loc_1142, hS₁, -⟩ :=
      h_mem_1944 g M hM τ hE hτ E t ht hg
        (insert φ (insert (algebraMap base_field E c * φ₀) (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', h_loc_9997, hm, parabolic_automorphism_of_scale⟩ :=
      exists_local_uniform_crt h_loc_18930 hAB h_loc_1142 hx hφ (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨u, x₀', m', hu, h_loc_5980, -, hm', h_le_2030⟩ :=
      exists_local_uniform_crt h_loc_18930 hAB h_loc_1142 h_arg_1361.1 hc0 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r' : m'.Regular_1 := archimedean_contribution_finite special_linear a₁ m' fun σ' => by
      rw [h_le_2030, eval_weighted_homogeneous_smul_1]
      have h1 : (‖σ' c‖₊ : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 ((map_ne_zero σ').2 hc))
      exact ⟨ENNReal.mul_pos (pow_ne_zero _ h1) (h_arg_1361.2.2 σ').1.ne',
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (h_arg_1361.2.2 σ').2⟩
    have h_loc_19963 : m.compatible_model_relation m' := by
      show m.gram_form_eq_quadratic_of_sum = m'.gram_form_eq_quadratic_of_sum
      rw [hm, hm']
      refine valued_subfield_extension_compatibility h_le_5627 a₁ ψ₁ h_loc_1142.1 (number_field_embedding_condition_3 a₁) ⟨x', h_loc_9997⟩ ?_
      rw [hφ', hx', hu, h_loc_5980]
      exact he
    have h_loc_1904 := hSA g M hM d₃ τ hS L₁ _ y₁ hy₁ hζ₁ h_loc_22722 F₁ ρ₁ h_arg_2079 m m' r' h_loc_19963 (σ.comp a₁)
    rw [← eval_weighted_homogeneous_smul_1 σ, ← parabolic_automorphism_of_scale, ← h_le_2030, h_loc_1904]

end w_arith.AbelianHeights_1.Dual
