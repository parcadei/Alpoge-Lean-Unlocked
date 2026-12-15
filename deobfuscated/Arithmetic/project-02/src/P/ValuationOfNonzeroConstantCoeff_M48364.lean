import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_generation_condition_holds

variable {K : Type} [Field K]

theorem valuation_lt_one_of_le {W P : ValuationSubring K} (h : W ≤ P) {x : K} (hx : P.valuation x < 1) :
    W.valuation x < 1 :=
  (ValuationSubring.mem_nonunits_iff (A := W)).1
    ((ValuationSubring.nonunits_le_nonunits.2 h)
      ((ValuationSubring.mem_nonunits_iff (A := P)).2 hx))

theorem valuation_of_nonzero_constant_coeff {P : ValuationSubring K} {x : K} (h0 : x ≠ 0) (h1 : x ∈ P) (h2 : x⁻¹ ∈ P) :
    P.valuation x = 1 := by
  have a := (P.valuation_le_one_iff x).2 h1
  have b := (P.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hpos : 0 < P.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact le_antisymm a ((inv_le_one₀ hpos).1 b)

theorem valuation_mul_lt_one_of_left_mem {P : ValuationSubring K} {a x : K} (ha : a ∈ P) (hx : P.valuation x < 1) :
    P.valuation (a * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff a).2 ha)) hx

end field_generation_condition_holds

theorem field_generation_condition_holds : field_generation_condition := by
  intro hb hcg polynomial_growth_of_matrix_bounds M Γ P₀ T B hB P hP W h_inj_58 hW
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax : IsLocalRing.maximalIdeal M.O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have h_mem_1101 : π ∈ IsLocalRing.maximalIdeal M.O := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have h_loc_4848 : Over M.F P := (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have hinj : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ≠ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have h_loc_1911 : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ∈ P ∧ (algebraMap M.O M.K a)⁻¹ ∈ P := by
    intro a _
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]
    exact ⟨h_loc_4848 _, h_loc_4848 _⟩
  have h_loc_14534 : ∀ a : M.O, a ≠ 0 → P.valuation (algebraMap M.O M.K a) = 1 := fun a ha =>
    field_generation_condition_holds.valuation_of_nonzero_constant_coeff (hinj a ha) (h_loc_1911 a ha).1 (h_loc_1911 a ha).2
  set p : M.K := algebraMap M.O M.K π with hp
  have uniformizer_ne_zero_1 : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hinj π uniformizer_ne_zero_1
  have hpP : p ∈ P := (h_loc_1911 π uniformizer_ne_zero_1).1
  have h_loc_9226 : p⁻¹ ∈ P := (h_loc_1911 π uniformizer_ne_zero_1).2
  have hpW : W.valuation p < 1 := hW.2 π h_mem_1101
  have height_ratio_le : ∀ c ∈ IsLocalRing.maximalIdeal M.O, ∃ c' : M.O, c = π * c' := by
    intro c hc
    rw [hmax, Ideal.mem_span_singleton'] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have h_loc_19122 : ∀ x, P.valuation x < 1 → x ∈ W := fun x hx =>
    (W.valuation_le_one_iff x).1 (field_generation_condition_holds.valuation_lt_one_of_le h_inj_58 hx).le
  have germ : ∀ Q A, CompatibleValuedDerivations Γ Q A → Dominates_1 W (A : Set M.K) →
      (∀ P' ∈ insert P₀ T, (A : Set M.K) ⊆ P' → P' = P) ∧
      (∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1) ∧
      ∀ y ∈ W, ∃ a ∈ A, P.valuation (y - a) < 1 := by
    intro Q A hA hdom
    have h_le_4083 : ∀ x ∈ A, x ∈ W := fun x hx => hdom.1 hx
    have h_loc_6647 : (A : Set M.K) ⊆ P := fun x hx => h_inj_58 (hdom.1 hx)
    obtain ⟨huniq, h_loc_10644⟩ := polynomial_growth_of_matrix_bounds M Γ Q A (insert P₀ T) hA hB.inertia_action_of_finite_order hB.place P
      (Set.mem_insert_of_mem _ hP) h_loc_6647
    have h_mem_608 : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) ≤ 1 := by
      intro f hf
      have : Γ.ρ f ∈ (Q : Set Γ.L) := hA.image ▸ ⟨f, hf, rfl⟩
      exact (Q.valuation_le_one_iff _).2 this
    have hunit : ∀ r (hr : r ∈ A), Q.valuation (Γ.ρ ⟨r, hA.le hr⟩) = 1 → r ≠ 0 ∧ r⁻¹ ∈ A := by
      intro r hr h1
      refine ⟨?_, hA.unit ⟨r, hA.le hr⟩ hr h1⟩
      rintro rfl
      have h0 : (⟨0, hA.le hr⟩ : Γ.V) = 0 := rfl
      rw [h0, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have h_loc_3218 : ∀ b (hb : b ∈ A), Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 →
        ∃ b' ∈ A, P.valuation (b - p * b') < 1 := by
      intro b h_loc_5200 hQ
      obtain ⟨c, hc, a, h_le_6884, ha⟩ := h_loc_10644 ⟨b, hA.le h_loc_5200⟩ h_loc_5200 hQ
      obtain ⟨c', rfl⟩ := height_ratio_le c hc
      refine ⟨c' • a, A.smul_mem h_le_6884 c', ?_⟩
      have e : (π * c') • a = p * (c' • a) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have ha' : P.valuation (b - (π * c') • a) < 1 := ha
      rwa [e] at ha'
    have h_le_3994 : ∀ b (hb : b ∈ A), W.valuation b < 1 → Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 := by
      intro b h_loc_5200 h_le_6269
      refine lt_of_le_of_ne (h_mem_608 _ h_loc_5200) fun h1 => ?_
      obtain ⟨h0, hinv⟩ := hunit b h_loc_5200 h1
      exact h_le_6269.ne (field_generation_condition_holds.valuation_of_nonzero_constant_coeff h0 (h_le_4083 b h_loc_5200) (h_le_4083 _ hinv))
    have h_exists_76 : ∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1 :=
      fun b hb h => h_loc_3218 b hb (h_le_3994 b hb h)
    have h_mem_2303 : p ∈ W := (W.valuation_le_one_iff p).1 hpW.le
    have hind : ∀ k : ℕ, ∀ y ∈ W, ∀ b ∈ A, P.valuation (p ^ k * y - b) < 1 →
        ∃ a ∈ A, P.valuation (y - a) < 1 := by
      intro k
      induction k with
      | zero => intro y _ b h_loc_5200 h; exact ⟨b, h_loc_5200, by simpa using h⟩
      | succ k ih =>
        intro y hy b h_loc_5200 h
        have h_le_6269 : W.valuation b < 1 := by
          have h1 : W.valuation (p ^ (k + 1) * y) < 1 := by
            have e : p ^ (k + 1) * y = (p ^ k * y) * p := by ring
            rw [e]
            exact field_generation_condition_holds.valuation_mul_lt_one_of_left_mem (mul_mem (W.pow_mem h_mem_2303 k) hy) hpW
          have h2 := field_generation_condition_holds.valuation_lt_one_of_le h_inj_58 h
          have e : b = p ^ (k + 1) * y - (p ^ (k + 1) * y - b) := by ring
          rw [e]
          exact Valuation.map_sub_lt _ h1 h2
        obtain ⟨b', h_arg_11594, hb'⟩ := h_exists_76 b h_loc_5200 h_le_6269
        refine ih y hy b' h_arg_11594 ?_
        have e : p ^ k * y - b' = p⁻¹ * ((p ^ (k + 1) * y - b) + (b - p * b')) := by
          field_simp
          ring
        rw [e]
        exact field_generation_condition_holds.valuation_mul_lt_one_of_left_mem h_loc_9226 (Valuation.map_add_lt _ h hb')
    refine ⟨huniq, h_exists_76, ?_⟩
    intro y hy
    obtain ⟨c, hc, h_loc_24499, -⟩ := hA.exists_chart_for_parameter_fiber
    obtain ⟨hD, -, h_mem_2477⟩ := hb.algebra_condition_4 M c hc
    have h_loc_19178 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := (h_mem_2477 x).1 hx
      have hx' : x = (algebraMap M.O M.K a)⁻¹ * (a • x) := by
        rw [Algebra.smul_def, inv_mul_cancel_left₀ (hinj a ha)]
      rw [hx']
      exact mul_mem (h_loc_1911 a ha).2 (h_loc_6647 (h_loc_24499 hax))
    obtain ⟨s, h_loc_15195, hs1, hsy⟩ :=
      ((hb.dedekind_condition_7 M.K _ hD.is_dedekind_domain hD.fraction).2.2 P h_loc_19178).1 y (h_inj_58 hy)
    obtain ⟨a1, harnack_imaginary_part, h_arg_3061⟩ := (h_mem_2477 s).1 h_loc_15195
    obtain ⟨a2, polynomial_differentiation, h_arg_5803⟩ := (h_mem_2477 (s * y)).1 hsy
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible polynomial_differentiation hπ
    obtain ⟨s2, det_eq_weight_two_minor⟩ : ∃ s2 : M.K, s2 = ((u : M.O) * a1) • s := ⟨_, rfl⟩
    have h_mem_1777 : s2 ∈ A := by rw [det_eq_weight_two_minor, mul_smul]; exact A.smul_mem (h_loc_24499 h_arg_3061) _
    obtain ⟨t1, mem_base_of_mem_dvr_localizations⟩ : ∃ t1 : M.K, t1 = a1 • (a2 • (s * y)) := ⟨_, rfl⟩
    have h_mem_1633 : t1 ∈ A := by rw [mem_base_of_mem_dvr_localizations]; exact A.smul_mem (h_loc_24499 h_arg_5803) _
    have hrel : p ^ m * (s2 * y) = t1 := by
      rw [det_eq_weight_two_minor, mem_base_of_mem_dvr_localizations, hu, hp]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have h_loc_22509 : P.valuation s2 = 1 := by
      rw [det_eq_weight_two_minor, Algebra.smul_def, map_mul, h_loc_14534 _ (mul_ne_zero u.ne_zero harnack_imaginary_part), one_mul]
      exact hs1
    have h_loc_16110 : ∃ (e : ℕ) (r : M.K), r ∈ A ∧ r ≠ 0 ∧ r⁻¹ ∈ A ∧
        P.valuation (s2 - p ^ e * r) < 1 := by
      by_contra hno
      have szp_100 : ∀ n : ℕ, ∃ r ∈ A, P.valuation (s2 - p ^ n * r) < 1 := by
        intro n
        induction n with
        | zero => exact ⟨s2, h_mem_1777, by simp⟩
        | succ n ih =>
          obtain ⟨r, h_le_1793, hr⟩ := ih
          rcases lt_or_eq_of_le (h_mem_608 ⟨r, hA.le h_le_1793⟩ h_le_1793) with hlt | heq
          · obtain ⟨b', h_arg_11594, hb'⟩ := h_loc_3218 r h_le_1793 hlt
            refine ⟨b', h_arg_11594, ?_⟩
            have e : s2 - p ^ (n + 1) * b' = (s2 - p ^ n * r) + p ^ n * (r - p * b') := by ring
            rw [e]
            exact Valuation.map_add_lt _ hr (field_generation_condition_holds.valuation_mul_lt_one_of_left_mem (pow_mem hpP n) hb')
          · obtain ⟨h0, hinv⟩ := hunit r h_le_1793 heq
            exact absurd ⟨n, r, h_le_1793, h0, hinv, hr⟩ hno
      let g : A →+* P :=
        { toFun := fun a => ⟨a.1, h_loc_6647 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let J : Ideal A := (IsLocalRing.maximalIdeal P).comap g
      have blo_104 : ∀ a : A, a ∈ J ↔ P.valuation (a : M.K) < 1 := fun a =>
        ValuationSubring.valuation_lt_one_iff P (g a)
      have : J.IsPrime := Ideal.comap_isPrime _ _
      have : IsNoetherianRing A := hA.noetherian
      let is_term_of_coordinate_selection : A := algebraMap M.O A π
      have h_mem_2162 : (is_term_of_coordinate_selection : M.K) = p := rfl
      let I : Ideal (A ⧸ J) := Ideal.span {Ideal.Quotient.mk J is_term_of_coordinate_selection}
      have hI : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ J) ∈ I := by rw [htop]; exact Submodule.mem_top
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, blo_104] at hz
        have hz' : W.valuation ((z : M.K) * p - 1) < 1 := by
          apply field_generation_condition_holds.valuation_lt_one_of_le h_inj_58
          have e : ((z * is_term_of_coordinate_selection - 1 : A) : M.K) = (z : M.K) * p - 1 := by
            push_cast
            rw [h_mem_2162]
          rw [← e]
          exact hz
        have h_lt_49 : W.valuation ((z : M.K) * p) < 1 := field_generation_condition_holds.valuation_mul_lt_one_of_left_mem (h_le_4083 _ z.2) hpW
        have e : (1 : M.K) = (z : M.K) * p - ((z : M.K) * p - 1) := by ring
        have h := Valuation.map_sub_lt W.valuation h_lt_49 hz'
        rw [← e, map_one] at h
        exact lt_irrefl _ h
      have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := I) hI
      have hmem : Ideal.Quotient.mk J ⟨s2, h_mem_1777⟩ ∈ (⊥ : Ideal (A ⧸ J)) := by
        rw [← hbot, Ideal.mem_iInf]
        intro n
        obtain ⟨r, h_le_1793, hr⟩ := szp_100 n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
        refine ⟨Ideal.Quotient.mk J ⟨r, h_le_1793⟩, ?_⟩
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq, blo_104]
        have e : ((⟨r, h_le_1793⟩ * is_term_of_coordinate_selection ^ n - ⟨s2, h_mem_1777⟩ : A) : M.K) = -(s2 - p ^ n * r) := by
          push_cast
          rw [h_mem_2162]
          ring
        rw [e, Valuation.map_neg]
        exact hr
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, blo_104] at hmem
      exact absurd h_loc_22509 (ne_of_lt hmem)
    obtain ⟨e, r, h_le_1793, hr0, h_mem_2272, hr⟩ := h_loc_16110
    refine hind (m + e) y hy (t1 * r⁻¹) (mul_mem h_mem_1633 h_mem_2272) ?_
    have e' : p ^ (m + e) * y - t1 * r⁻¹ = p ^ m * y * r⁻¹ * -(s2 - p ^ e * r) := by
      rw [← hrel]
      field_simp
      ring
    rw [e']
    refine field_generation_condition_holds.valuation_mul_lt_one_of_left_mem ?_ (by rw [Valuation.map_neg]; exact hr)
    exact mul_mem (mul_mem (pow_mem hpP m) (h_inj_58 hy)) (h_loc_6647 h_mem_2272)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨Q, A, hA, hdom⟩ := hcg M Γ W hW
    obtain ⟨-, h_exists_76, hsurj⟩ := germ Q A hA hdom
    have h_loc_1835 : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
    obtain ⟨a, h_le_6884, ha⟩ := hsurj y h_loc_1835
    have h_loc_11090 : W.valuation a < 1 := by
      have e : a = y - (y - a) := by ring
      rw [e]
      exact Valuation.map_sub_lt _ hy (field_generation_condition_holds.valuation_lt_one_of_le h_inj_58 ha)
    obtain ⟨b', h_arg_11594, hb'⟩ := h_exists_76 a h_le_6884 h_loc_11090
    refine ⟨π, h_mem_1101, p⁻¹ * y, ?_, ?_⟩
    · have e : p⁻¹ * y = p⁻¹ * (y - a) + p⁻¹ * (a - p * b') + b' := by
        field_simp
        ring
      rw [e]
      exact add_mem (add_mem (h_loc_19122 _ (field_generation_condition_holds.valuation_mul_lt_one_of_left_mem h_loc_9226 ha))
        (h_loc_19122 _ (field_generation_condition_holds.valuation_mul_lt_one_of_left_mem h_loc_9226 hb'))) (hdom.1 h_arg_11594)
    · rw [Algebra.smul_def, ← hp, mul_inv_cancel_left₀ hp0]
  · intro Q A hA hdom
    obtain ⟨huniq, -, hsurj⟩ := germ Q A hA hdom
    refine ⟨fun f hf => ?_, fun y => ⟨hsurj y, ?_⟩⟩
    · obtain ⟨h_ne_zero_128, hfP⟩ := (hB.mem f).1 hf
      obtain ⟨a, ha, haf⟩ := hA.normal f fun P' h_arg_11445 h_arg_689 => by
        by_cases h : P' = P₀
        · rw [h] at h_arg_689
          have h' := huniq P₀ (Set.mem_insert _ _) h_arg_689
          exact absurd (by rw [h']; exact hP) hB.off
        · exact hfP P' h h_arg_11445
      exact hA.exists_forall_of_finite_prefix f h_ne_zero_128 a ha haf
    · rintro ⟨a, h_le_6884, ha⟩
      have e : y = a + (y - a) := by ring
      rw [e]
      exact add_mem (hdom.1 h_le_6884) (h_loc_19122 _ ha)

end w_arith.SmoothCurve_1
