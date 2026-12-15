import P.AdmissibleHeightIndexOfAdaptedBasis_M21329
import P.TowerMonotone_M80986
import P.DerivationMvPolynomialAeval_M83787

namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Module Height w_arith.V.EffectiveForm_1 number_field_valuation_comparison_2
open Fintype (card)
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition)

namespace number_field_valuation_comparison_2

theorem bounded_rename_of_le {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded_1 b P) : Bounded_1 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem effective_form_bound_mono {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : Bounded_1 b P) :
    Bounded_1 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {b b' : ℕ} {t : σ → F} (h : b ≤ b')
    (ht : Exceptional_1 b t) : Exceptional_1 b' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, effective_form_bound_mono h hb, hz⟩

end number_field_valuation_comparison_2

theorem field_point_height_estimate : number_field_valuation_comparison_2 := by
  intro hreg ring_hom_ext_of_surjective_mod h_loc_11385 h_linIndep_45 hdiag g σ ν _ _ _ _ ρ hcard hρ F _ _ exists_weighted_homogeneous_monic_relation x v htan
  by_cases hex : Exceptional_1 (arithmetic_dimension_bound g) (x ∘ .inl)
  · exact .inl hex
  right
  have hσ : card σ ≤ g := (Nat.le_add_right _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  have hν : card ν ≤ g := (Nat.le_add_left _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  obtain ⟨h_loc_21800, hs₀, -⟩ := ring_hom_ext_of_surjective_mod.2
  have : IsEmpty (Fin h_loc_21800.s) := by rw [hs₀]; infer_instance
  have h_loc_18716 : ∀ i, projective_point_field_condition 2 (size (g + 1)) (equations (π := Empty) ρ i) := by
    rintro (t | l)
    · exact ⟨by simp [equations], by simp [equations, w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height]⟩
    · exact projective_point_field_condition_mono_1 (by norm_num) le_rfl ((Nat.le_succ g).trans (one_add_sum_pos_and_ge _))
        (bounded_rename_of_le Sum.inr_injective (hρ l))
  obtain ⟨𝒢, ε, c, e, hc, -, hT, h_le_4880⟩ := h_loc_11385 ℚ F h_loc_21800 (g + 1) 2 (g + 1) Empty (σ ⊕ ν) Empty.elim
    (Finset.univ.image Sum.inl) (equations ρ) x (by omega) le_rfl le_rfl
    (by rw [Fintype.card_empty, zero_add]; exact hcard.trans (Nat.le_succ g |>.trans Nat.lt_two_pow_self.le))
    (fun k => k.elim) h_loc_18716 (extended_polynomial_coordinate_condition htan _)
  let ψ : σ → Fin 𝒢.s := fun s => e (.inr ⟨.inl s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun s t h => ?_, fun b => ?_⟩
    · simpa using e.injective h
    · rcases hb : e.symm b with k | ⟨i, hi⟩
      · exact isEmptyElim k
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨s, by rw [← e.apply_symm_apply b, hb]⟩
  let φ : Fin 𝒢.s → σ := (Equiv.ofBijective ψ hψ).symm
  have hψφ : ∀ b, ψ (φ b) = b := (Equiv.ofBijective ψ hψ).apply_symm_apply
  have h_loc_18615 : ∀ b, 𝒢.T b = c (.inl (φ b)) := fun b =>
    (congrArg 𝒢.T (hψφ b).symm).trans (hT _)
  have hφ : Function.Injective φ := (Equiv.ofBijective ψ hψ).symm.injective
  have hs : 𝒢.s ≤ g + 1 := by
    have := Fintype.card_congr (Equiv.ofBijective ψ hψ)
    rw [Fintype.card_fin] at this
    omega
  have h_loc_24499 : ∀ l, c l ∈ 𝒢.z.A := fun l => (hc l).1.1
  have hx : x = 𝒢.z.val ∘ c := funext fun l => (hc l).2.symm
  have hxq : ∀ q, aeval x q = 𝒢.z.val (aeval c q) := fun q => by
    rw [hx, (place_aeval 𝒢.z c h_loc_24499 q).2]
  have h_le_2285 : 𝒢.ArithmeticScaleConditions (g + 1) 2 (g + 1 + submodule_dimension_bound_of_span (g + 1) 1) 2 := by
    refine ⟨hs, by omega, le_rfl, fun H hH h_le_7456 house_zero_2 => hex ⟨rename φ H, fun h0 => hH ?_, ?_, ?_⟩⟩
    · exact rename_injective φ hφ (h0.trans (map_zero _).symm)
    · exact effective_form_bound_mono (polynomial_size_le_arithmetic_dimension g) (bounded_rename_of_le hφ (b := size (polynomial_dimension_bound g)) h_le_7456)
    · have h_loc_24996 : (x ∘ Sum.inl) ∘ φ = 𝒢.z.val ∘ 𝒢.T := funext fun b => by simp [h_loc_18615, hx]
      rw [aeval_rename, h_loc_24996]
      exact house_zero_2
  have hR := hreg F 𝒢 (g + 1) 2 (g + 1 + submodule_dimension_bound_of_span (g + 1) 1)
  have hme_109 := hR.2.1 le_rfl
  have h_loc_1476 : ∀ b l, 𝒢.D b (c l) ∈ 𝒢.z.A := fun b l =>
    (hR.2.2.2.2.2.1 (c l) (𝒢.D b) h_le_2285 (hc l).1 fun i => hme_109.1.2 b i).1
  have hrel : ∀ l : ν, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, projective_point_field_condition 2 (size (polynomial_dimension_bound g)) P ∧
      aeval (fun o => o.elim (c (.inr l)) 𝒢.T) P = 0 ∧
      aeval (fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T)) (pderiv none P) ≠ 0 := fun l =>
    (h_linIndep_45 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 (g + 1) 2 (g + 1 + submodule_dimension_bound_of_span (g + 1) 1) (c (.inr l)) h_le_2285 𝒢.basis.1
      hme_109.2 (hc _).1 fun d hd => by rw [hR.2.2.1 d]; simp [hd]
  choose P h_arg_10265 h_loc_11745 h_arg_3684 using hrel
  let R : ν → MvPolynomial (Option σ) ℤ := fun l => rename (Option.map φ) (P l)
  have is_unit_of_matrix_base_change : Function.Injective (Option.map φ) := Option.map_injective hφ
  have hcR : ∀ l, aeval c (collapse_dual_numbers R l) = 0 := fun l => by
    have hf : c ∘ ((fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ) =
        fun o => o.elim (c (.inr l)) 𝒢.T := by
      funext o
      cases o with
      | none => rfl
      | some b => simp [h_loc_18615]
    simp only [collapse_dual_numbers, R, rename_rename, aeval_rename, hf]
    exact h_loc_11745 l
  have hz : ∀ l, aeval x (collapse_dual_numbers R l) = 0 := fun l => by rw [hxq, hcR, place_val_zero]
  have h_loc_14836 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0 := by
    intro l
    have e1 : pderiv none (R l) = rename (Option.map φ) (pderiv none (P l)) := pderiv_rename is_unit_of_matrix_base_change none (P l)
    have hf : (x ∘ fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ =
        fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T) := by
      funext o
      cases o with
      | none => simp [hx]
      | some b => simp [h_loc_18615, hx]
    rw [e1, aeval_rename, hf]
    exact h_arg_3684 l
  have h_mem_2323 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (collapse_dual_numbers R l)) = 0 := by
    intro s l
    have h_ne_126 : ∀ q : MvPolynomial (σ ⊕ ν) ℤ, aeval c q = 0 →
        ∑ k, 𝒢.z.val (𝒢.D (ψ s) (c k)) * aeval x (pderiv k q) = 0 := fun q hq => by
      have h := valuation_of_derivative_eval 𝒢.z (𝒢.D (ψ s)) c h_loc_24499 (fun k => h_loc_1476 _ k) q
      rw [hq, map_zero, place_val_zero, ← hx] at h
      exact h.symm
    have hw : (fun k => 𝒢.z.val (𝒢.D (ψ s) (c k))) = v s := by
      refine tangent_coordinate_extension htan s _ (fun t => ?_) (fun j => h_ne_126 _ ?_)
      · have h1 : c (.inl t) = 𝒢.T (ψ t) :=
          (hT ⟨.inl t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).symm
        simp only [h1, 𝒢.dual, hψ.1.eq_iff]
        split_ifs <;> simp [val_100, place_val_zero]
      · have h := h_le_4880 (.inr j) (by simp)
        simpa [equations, aeval_rename] using h
    have h := h_ne_126 _ (hcR l)
    simpa only [congrFun hw] using h
  have h_loc_22475 : Tangent_1 (collapse_dual_numbers R) x v := dual_number_relations_vanish R x v hz h_loc_14836 htan.2.2.1 h_mem_2323
  have hRb : ∀ l, Bounded_1 (2 ^ 2 ^ polynomial_dimension_bound g) (R l) := fun l => bounded_rename_of_le is_unit_of_matrix_base_change (h_arg_10265 l)
  have hν' : card ν ≤ 2 ^ 2 ^ polynomial_dimension_bound g := hν.trans (size_polynomial_dimension_bound_gt g).le
  rcases hdiag g (2 ^ polynomial_dimension_bound g) σ ν R hσ hν' hRb F x v h_loc_22475 with h_loc_16384 | hbound
  · exact absurd (exceptional_mono_1 (growth_le_arithmetic_dimension exists_weighted_homogeneous_monic_relation) h_loc_16384) hex
  intro a b ha hb
  have h := hbound a b ha hb
  dsimp only at h
  have hβ : (g : ℝ) + 1 ≤ 2 ^ 2 ^ polynomial_dimension_bound g := by
    have h' : g + 1 ≤ 2 ^ 2 ^ polynomial_dimension_bound g := size_polynomial_dimension_bound_gt g
    exact_mod_cast h'
  have hinv : (1 / 2 ^ 2 ^ polynomial_dimension_bound g : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos g) hβ
  have h_loc_17533 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h_loc_19967 : 0 ≤ ∑ j, logHeight₁ (x (.inr j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : (1 / 2 ^ 2 ^ polynomial_dimension_bound g : ℝ) * ∑ i, logHeight₁ (x (.inl i)) ≤
      1 / ((g : ℝ) + 1) * ∑ l, logHeight₁ (x l) := by
    rw [Fintype.sum_sum_type]
    calc (1 / 2 ^ 2 ^ polynomial_dimension_bound g : ℝ) * ∑ i, logHeight₁ (x (.inl i))
        ≤ 1 / ((g : ℝ) + 1) * ∑ i, logHeight₁ (x (.inl i)) := mul_le_mul_of_nonneg_right hinv h_loc_17533
      _ ≤ 1 / ((g : ℝ) + 1) * (∑ i, logHeight₁ (x (.inl i)) + ∑ j, logHeight₁ (x (.inr j))) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr (Nat.cast_add_one_pos g)).le
  have h2 : (degree_growth_bound (g + finrank ℚ F) (2 ^ polynomial_dimension_bound g) : ℝ) ≤ arithmetic_dimension_bound g := by
    exact_mod_cast growth_le_arithmetic_dimension exists_weighted_homogeneous_monic_relation
  linarith

end w_arith.V.number_field_polynomial_2
