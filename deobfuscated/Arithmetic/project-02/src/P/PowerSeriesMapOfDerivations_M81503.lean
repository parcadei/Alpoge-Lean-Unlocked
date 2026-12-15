import P.AdmissibleScale_M56606

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1 MvPolynomial

namespace has_rational_specialization

variable {E : Type} [Field E] [NumberField E] [Algebra E base_field]

omit [NumberField E] in
lemma aeval_up {ι : Type} (x : ι → E) (p : MvPolynomial ι ℤ) :
    aeval (fun i => up (x i)) p = up (aeval x p) :=
  MvPolynomial.aeval_algebraMap_apply base_field x p

lemma transport_intertwining_up {s : ℕ} (b w : Fin s → E) (π : Fin s × Fin s) :
    arithmetic_function_family_of_intertwining (fun i => up (b i)) (fun i => up (w i)) π = up (arithmetic_function_family_of_intertwining b w π) := by
  simp [arithmetic_function_family_of_intertwining]

lemma power_series_map_of_derivations {v : AbsoluteValue base_field ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (wed_100 : ∀ a : E, v (up a) = l a ^ t) (x y : E) :
    (v (up x) ≤ v (up y) ↔ l x ≤ l y) ∧ (v (up x) < v (up y) ↔ l x < l y) := by
  rw [wed_100, wed_100]
  exact ⟨Real.rpow_le_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht,
    Real.rpow_lt_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht⟩

lemma valuative_rank_one_bounds_up {v : AbsoluteValue base_field ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (wed_100 : ∀ a : E, v (up a) = l a ^ t) {s r : ℕ} (b : Fin s → E) (u : Fin r → Fin s → E) (p : ℕ)
    (h : ValuativeRankOneBounds l b u p) : ValuativeRankOneBounds v (fun i => up (b i)) (fun a i => up (u a i)) p := by
  have le := fun x y => (power_series_map_of_derivations ht wed_100 x y).1
  have lt := fun x y => (power_series_map_of_derivations ht wed_100 x y).2
  have eq : ∀ x y : E, v (up x) = v (up y) → l x = l y := fun x y h =>
    le_antisymm ((le x y).1 h.le) ((le y x).1 h.ge)
  have e1 : v (up (1 : E)) = 1 := by simp
  have l1 : l (1 : E) = 1 := map_one l
  obtain ⟨⟨ρ, c0, h1, h2, h3⟩, hc, hu, hr⟩ := h
  refine ⟨⟨fun a => up (ρ a), fun π => up (c0 π), fun a => ?_, fun π => ?_, fun a π => ?_⟩,
    fun a i => ?_, fun a i hi => ?_, fun a i j l' hj hl heq => ?_⟩
  · have hx : (p : base_field) * up (ρ a) = up ((p : E) * ρ a) := by simp
    show v ((p : base_field) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h1 a).trans_eq l1.symm)).trans_eq e1
  · exact ((le _ 1).2 ((h2 π).trans_eq l1.symm)).trans_eq e1
  · have hx : arithmetic_function_family_of_intertwining (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a) =
        up (arithmetic_function_family_of_intertwining b (u a) π - c0 π * ρ a) := by simp [arithmetic_function_family_of_intertwining]
    show v (arithmetic_function_family_of_intertwining (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h3 a π).trans_eq l1.symm)).trans_eq e1
  · have hx : (p : base_field) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : base_field) * up (u a i)) ≤ v (up (b i))
    rw [hx]; exact (le _ _).2 (hc a i)
  · have h_loc_21736 : l (b i) = 1 := (eq (b i) 1 (hi.trans e1.symm)).trans l1
    have hx : (p : base_field) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : base_field) * up (u a i)) < 1
    rw [hx]; exact ((lt _ 1).2 ((hu a i h_loc_21736).trans_eq l1.symm)).trans_eq e1
  · have hb1 : up (b i) - up (b j) = up (b i - b j) := by simp
    have hb2 : up (b i) - up (b l') = up (b i - b l') := by simp
    have heq' : l (b i - b j) = l (b i - b l') := eq _ _ (by rw [← hb1, ← hb2]; exact heq)
    have hx : (p : base_field) * (arithmetic_function_family_of_intertwining (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        arithmetic_function_family_of_intertwining (fun i => up (b i)) (fun i => up (u a i)) (i, l')) =
        up ((p : E) * (arithmetic_function_family_of_intertwining b (u a) (i, j) - arithmetic_function_family_of_intertwining b (u a) (i, l'))) := by simp [arithmetic_function_family_of_intertwining]
    show v ((p : base_field) * (arithmetic_function_family_of_intertwining (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        arithmetic_function_family_of_intertwining (fun i => up (b i)) (fun i => up (u a i)) (i, l'))) < 1
    rw [hx]; exact ((lt _ 1).2 ((hr a i j l' hj hl heq').trans_eq l1.symm)).trans_eq e1

end has_rational_specialization

open has_rational_specialization in
theorem rational_specialization_exists : has_rational_specialization := by
  intro ValuationDegreeRules h_loc_667 hE d s A ε hε
  obtain ⟨D, hD⟩ := h_loc_667 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, h_diff, int_109⟩ := hE D s A (ε / (s * D + 1)) hε'
  refine ⟨Z, h_diff, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, h_le_1681, hFE, h_loc_16184, hγ⟩ := hD F hF b hb
  choose b' hb' using h_loc_16184
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have eva_108 : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨polynomial_condition_6, polynomial_compatibility_6⟩, h_loc_5482, h_le_1859, polynomial_support_condition_holds_4⟩ := int_109 E b' h_le_1681 hinj eva_108
  have h_ne_zero_173 : 0 ≤ ht (fun i => up (b' i)) :=
    (ValuationDegreeRules.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (ValuationDegreeRules.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_1681) h_ne_zero_173
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v wed_100 p hp hvp => ?_⟩⟩
  · have h_loc_23187 : aeval b' p = 0 := (algebraMap E base_field).injective (by rw [map_zero, ← h0]; exact (aeval_up b' p).symm)
    have := polynomial_condition_6 a p hp h_loc_23187
    have hg : ∀ i, prime_factors_at_chart (fun i => up (b' i)) p i = up (prime_factors_at_chart b' p i) := fun i => aeval_up b' (pderiv i p)
    calc ∑ i, up (u a i) * prime_factors_at_chart (fun i => up (b' i)) p i = ∑ i, up (u a i * prime_factors_at_chart b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * prime_factors_at_chart b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E base_field)
  · rcases polynomial_compatibility_6 n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aeval_up (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E base_field))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := base_field)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E base_field).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← h_loc_5482 φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := h_le_1859 (InfinitePlace.mk (σ.comp (algebraMap E base_field))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E base_field)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (arithmetic_function_family_of_intertwining (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E base_field)) (arithmetic_function_family_of_intertwining b' (u a) π)‖ := by rw [transport_intertwining_up]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := ValuationDegreeRules.restrict E v wed_100 ⟨p, hp.ne_zero, hvp⟩
    have mul_map_div_of_fixed : l (p : E) < 1 := by
      have := (power_series_map_of_derivations ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact valuative_rank_one_bounds_up ht htv b' u p (polynomial_support_condition_holds_4 l p hp mul_map_div_of_fixed)

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
